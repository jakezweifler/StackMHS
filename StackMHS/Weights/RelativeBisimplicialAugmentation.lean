module

public import StackMHS.Weights.RelativeBisimplicialExact
public import StackMHS.Descent.BisimplicialStabilization
public import StackMHS.Descent.TotalizationRows

/-!
# Filtered augmentation of the resolution

Start with a simplicial family of augmented simplicial objects. Exchange
the directions using the Koszul sign so that the new outer variable is
the degree in the resolution. Map its successive skeleta to the same
ambient simplicial cell. On the first column this is precisely the map
of vertices to the ambient object.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open StackMHS.Descent
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

namespace StackMHS.Weights.RelativeBisimplicial

open BisimplicialTower

variable {C : Type*} [Category* C]
  (A : SimplicialObject (SimplicialObject.Augmented C))
  {X : SimplicialObject C} (u : A ⋙ point ⟶ X) (m : ℕ)

/-- Outer degree is the index in the resolution, inner degree is the atlas index. -/
abbrev rows := (A ⋙ drop).flip

/-- The augmentation from row zero. -/
def vertex : (rows A) _⦋0⦌ ⟶ A ⋙ point where
  app i := (A.obj i).hom.app (op ⦋0⦌)
  naturality _ _ f := SimplicialObject.Augmented.w₀ (A.map f)

/-- Augment the resolution and map into the ambient scheme. -/
def augment (l : ℕ) : Bisimplicial.obj l m (rows A) ⟶ SimplicialCell.obj m X :=
  (Bisimplicial.transpose l m (rows A)).hom ≫
    Bisimplicial.augmentation A m l ≫ SimplicialCell.map m u

theorem outer_eq {i j : ℕ} (h : i ≤ j) :
    Bisimplicial.outer (rows A) h m = Bisimplicial.incl (rows A) h (le_refl m) :=
  Cell.Hom.ext fun i j => (Bisimplicial.outer_row (rows A) h i.1 i.2).unique
    (Bisimplicial.incl_row (rows A) h (le_refl m) i.1 i.2) j

theorem outer_augment {i j : ℕ} (h : i ≤ j) :
    Bisimplicial.outer (rows A) h m ≫ augment A u m j = augment A u m i := by
  have ht := Bisimplicial.incl_transpose (rows A) h (le_refl m)
  have ha := Bisimplicial.incl_augmentation A (le_refl m) h
  rw [SimplicialCell.incl_refl, Category.comp_id] at ha
  rw [outer_eq, augment, augment, ← Category.assoc, ht, Category.assoc]
  congr 1
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ SimplicialCell.map m u) ha)

section First

theorem project_row (j : Fin (m + 1)) :
    (project (SimplicialCell.functor C m) (rows A) 0).Row
      ⟨(0 : Fin 1), j⟩ j (of (𝟙 _)) := by
  let F := SimplicialCell.functor C m
  have h₁ : (Totalization.map F (SimplicialTower.projection (rows A) 0)).Row
      ⟨(0 : Fin 1), j⟩ ⟨(), j⟩ (of (𝟙 _)) := by
    apply Totalization.map_row_of F
      (((SimplicialCell.obj 0 (rows A)).topProj_spot (Fin.last 0)
        (SimplicialTower.lastDegree (rows A) 0) ()).toRow)
    rw [F.map_id]
    exact Cell.Hom.Row.id _
  have h₂ : (singleShiftIso F ((rows A) _⦋0⦌) 0).hom.Row ⟨(), j⟩ j (of (𝟙 _)) := by
    unfold singleShiftIso
    exact Cell.diagIso_hom_row ..
  have h := h₁.comp h₂
  erw [id_comp] at h
  exact h

theorem augment_zero : augment A u m 0 =
    project (SimplicialCell.functor C m) (rows A) 0 ≫
      (SimplicialCell.obj m ((rows A) _⦋0⦌)).shiftZeroIso.hom ≫
      SimplicialCell.map m (vertex A ≫ u) := by
  apply Cell.Hom.ext
  rintro ⟨i, j⟩ k
  obtain rfl : i = (0 : Fin 1) := Fin.ext (by change (i : Fin 1).val = 0; omega)
  have h := (Bisimplicial.transpose_hom_row 0 m (rows A) 0 j).comp
    ((Bisimplicial.augmentation_row m 0 A j 0).comp (SimplicialCell.map_row m u j))
  have hz : (SimplicialCell.obj m ((rows A) _⦋0⦌)).shiftZeroIso.hom.Row j j
      (of (𝟙 _)) := by
    constructor
    · exact ZArrow.delta_self _ _
    · intro k hk
      exact ZArrow.delta_of_ne _ hk.symm
  have h' := (project_row A m j).comp
    (hz.comp (SimplicialCell.map_row m (vertex A ≫ u) j))
  erw [Bisimplicial.koszul, Fin.val_zero, Nat.cast_zero, zero_mul, Cx.sign_zero,
    one_smul, id_comp, SimplicialCell.augmentation_zero, SimplicialCell.epsilon, of_comp_of] at h
  erw [id_comp, id_comp] at h'
  exact h.unique h' k

end First

/-- Count retained resolution rows, including the case of no rows at all. -/
abbrev source (i : ℕ) :=
  Totalization.obj (SimplicialCell.functor C m) (SimplicialTower.partialCell (rows A) i)

instance source_empty : IsEmpty (source A m 0).ι := ⟨fun i => Empty.elim i.1⟩

def partialAugment : ∀ i : ℕ, source A m i ⟶ SimplicialCell.obj m X
  | 0 => 0
  | i + 1 => augment A u m i

abbrev sourceInclusion {i j : ℕ} (h : i ≤ j) : source A m i ⟶ source A m j :=
  inclusion (SimplicialCell.functor C m) (rows A) h

theorem sourceInclusion_augment {i j : ℕ} (h : i ≤ j) :
    sourceInclusion A m h ≫ partialAugment A u m j = partialAugment A u m i ≫ 𝟙 _ := by
  rw [Category.comp_id]
  cases i with
  | zero => exact Cell.Hom.ext fun k _ => isEmptyElim k
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact outer_augment A u m (Nat.le_of_succ_le_succ h)

end StackMHS.Weights.RelativeBisimplicial
