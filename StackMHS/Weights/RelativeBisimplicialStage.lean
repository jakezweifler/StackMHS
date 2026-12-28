module

public import StackMHS.Weights.RelativeBisimplicialAugmentation

/-!
# The tower of augmented resolution cells

Stage zero is empty. At stage one only the ambient cell remains, and
stage p+2 is the cone of the augmentation through resolution degree p.
The cone of every consecutive inclusion projects quasi-isomorphically
to its actual column for arbitrary cochain coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cell
open StackMHS.Descent
open SimplicialObject.Augmented (point)
open scoped Simplicial

namespace StackMHS.Weights.RelativeBisimplicial

open BisimplicialTower (column_exact project inclusion_project)
open SimplicialTower (count count_antitone)

variable {C : Type*} [Category* C] {i j k : ℕ}
  (A : SimplicialObject (SimplicialObject.Augmented C))
  {X : SimplicialObject C} (u : A ⋙ point ⟶ X) (m : ℕ)

/-- The stages of the augmented filtration in increasing order. -/
def stage : ℕ → Cell C
  | 0 => Cell.empty C
  | i + 1 => cone (partialAugment A u m i)

/-- Inclusion of two filtered pieces. -/
def inc (h : i ≤ j) : stage A u m i ⟶ stage A u m j := by
  cases i with
  | zero => exact 0
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact coneMap _ _ _ _ (sourceInclusion_augment A u m (Nat.le_of_succ_le_succ h))

@[simp] theorem inc_refl (i : ℕ) : inc A u m (le_refl i) = 𝟙 _ := by
  cases i with
  | zero => exact @Subsingleton.elim (Cell.empty C ⟶ Cell.empty C) _ _ _
  | succ i =>
    have hid : sourceInclusion A m (le_refl i) = 𝟙 _ := by
      rw [sourceInclusion, BisimplicialTower.inclusion, SimplicialTower.inc_refl,
        Totalization.map_id]
    change coneMap _ _ _ _ (sourceInclusion_augment A u m (le_refl i)) = 𝟙 _
    simp [hid]

@[simp] theorem inc_comp (h : i ≤ j) (g : j ≤ k) :
    inc A u m h ≫ inc A u m g = inc A u m (h.trans g) := by
  cases i with
  | zero => exact @Subsingleton.elim (Cell.empty C ⟶ stage A u m k) _ _ _
  | succ i =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    let a := Nat.le_of_succ_le_succ h
    let b := Nat.le_of_succ_le_succ g
    have hc : sourceInclusion A m a ≫ sourceInclusion A m b = sourceInclusion A m (a.trans b) := by
      rw [sourceInclusion, sourceInclusion, sourceInclusion, BisimplicialTower.inclusion,
        BisimplicialTower.inclusion, BisimplicialTower.inclusion, ← Totalization.map_comp,
        SimplicialTower.inc_comp]
    change coneMap _ _ _ _ (sourceInclusion_augment A u m a) ≫
      coneMap _ _ _ _ (sourceInclusion_augment A u m b) =
        coneMap _ _ _ _ (sourceInclusion_augment A u m (a.trans b))
    rw [coneMap_comp]
    simp [hc]

/-- The reversed diagram for the spectral object. -/
def tower (l : ℕ) : Fin (l + 1) ⥤ (Cell C)ᵒᵖ where
  obj i := op (stage A u m (count i))
  map f := (inc A u m (count_antitone (leOfHom f))).op
  map_id i := by rw [inc_refl, op_id]
  map_comp f g := by rw [← op_comp, inc_comp]

theorem starts_empty (l : ℕ) : ((tower A u m l).obj ⊤).unop = Cell.empty C := by
  change stage A u m (l - l) = _
  rw [Nat.sub_self]
  rfl

/-- The cell added at a positive stage, with one shift for the cone. -/
abbrev positive (p : ℕ) :=
  ((SimplicialCell.obj m ((rows A) _⦋p⦌)).shift (p : ℤ)).shift 1

/-- Arity zero contributes the ambient complex, and arity p+1 contributes
resolution degree p shifted by p+1. -/
def layer (X : SimplicialObject C) : ℕ → Cell C
  | 0 => SimplicialCell.obj m X
  | p + 1 => positive A m p

/-- The quotient maps, including the ambient quotient. -/
def proj : ∀ p : ℕ, stage A u m (p + 1) ⟶ layer A m X p
  | 0 => (initialIso (partialAugment A u m 0)).hom
  | p + 1 => coneProjection (partialAugment A u m (p + 1))
      (project (SimplicialCell.functor C m) (rows A) p)

theorem inc_proj (p : ℕ) : inc A u m (Nat.le_succ p) ≫ proj A u m p = 0 := by
  cases p with
  | zero => exact @Subsingleton.elim (Cell.empty C ⟶ layer A m X 0) _ _ _
  | succ p =>
    exact coneMap_projection _ _ (sourceInclusion_augment A u m (Nat.le_succ p))
      (inclusion_project (SimplicialCell.functor C m) (rows A) p)

/-- Consecutive quotient in the cone filtration. -/
abbrev piece (p : ℕ) := coneDesc _ _ (inc_proj A u m p)

variable (P : Cᵒᵖ ⥤ Cx)

theorem layer_exact (p : ℕ) :
    Cx.ShortExact (pull P (proj A u m p)) (pull P (inc A u m (Nat.le_succ p))) := by
  cases p with
  | zero => exact initial_exact P (partialAugment A u m 0)
  | succ p =>
    exact coneMap_exact P (column_exact (SimplicialCell.functor C m) P (rows A) p) _ _
      (sourceInclusion_augment A u m (Nat.le_succ p))

theorem qiso_piece (p : ℕ) : (pull P (piece A u m p)).Qiso :=
  SimplicialTower.qiso_coneDesc P _ _ (inc_proj A u m p) (layer_exact A u m P p)

/-- The connecting morphism of the tower is the one of the short exact
sequence of cochain complexes. -/
theorem connecting_piece (p : ℕ) {a b : ℤ} (e : a + 1 = b)
    (x : ((layer A m X p).coh P).H a) :
    CellTower.connecting (inc A u m (Nat.le_succ p)) (inc A u m (Nat.le_succ (p + 1))) P e
      ((pull P (piece A u m p)).H a x) =
      (pull P (piece A u m (p + 1))).H b ((layer_exact A u m P (p + 1)).δ e
        ((pull P (proj A u m p)).H a x)) := by
  unfold CellTower.connecting
  rw [AddMonoidHom.comp_apply]
  erw [← AddMonoidHom.comp_apply ((pull P (inCone (inc A u m (Nat.le_succ p)))).H a),
    ← Cx.comp_H, ← pull_comp, inCone_desc]
  exact (SimplicialTower.coneDesc_δ P _ _ (inc_proj A u m (p + 1))
    (layer_exact A u m P (p + 1)) e _).symm

end StackMHS.Weights.RelativeBisimplicial
