/-
The degreewise exactness argument below follows the method of OpenAI,
openai/math, Apache License 2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/MixedTate/Cell/PeelCoh.lean,
Cell.Cut.shortExact. Here the projection is onto a shifted singleton and
the source of the inclusion is the actual shorter simplicial truncation.
-/
module

public import StackMHS.Weights.SpectralObjectCellSimplicial
public import StackMHS.Descent.Stabilization
public import StackMHS.Betti.Cell.Peel

/-!
# The new interval of a simplicial truncation

Extension by zero in a single cochain degree supplies surjectivity of the
restriction. Its kernel consists precisely of cochains supported at the last
simplicial level. The canonical map from the interval cone to the shifted
singleton induces a quasi-isomorphism by the fiber comparison of this short
exact sequence.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx) (X : SimplicialObject C)

section General

open Cell

variable {A B D : Cell C} (f : A ⟶ B) (g : B ⟶ D) (h : f ≫ g = 0)
  (hs : Cx.ShortExact (pull P g) (pull P f))

/-- The cochain comparison from a cone to the kernel is the standard fiber map. -/
theorem coneDesc_fiber :
    (cohConeIso P f).hom.comp (pull P (coneDesc f g h)) = hs.toFiber := by
  apply Cx.Hom.ext
  intro n x
  rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply, Cx.ShortExact.toFiber_f_apply]
  apply Cx.fiber.ext
  · apply coh_ext
    intro i q
    simp [val_pull]
  · apply coh_ext
    intro i q
    simp [val_pull]

include hs in
theorem qiso_coneDesc : (pull P (coneDesc f g h)).Qiso := by
  apply (Cx.iso_qiso (cohConeIso P f)).cancel_left
  rw [coneDesc_fiber P f g h hs]
  exact hs.qiso_toFiber

end General

/-- The singleton in simplicial degree p, shifted to that degree. -/
abbrev layer (p : ℕ) := (Cell.single (X _⦋p⦌)).shift (p : ℤ)

theorem lastDegree (p : ℕ) : (obj p X).TopDegree (Fin.last p) := by
  intro i
  change (i.val : ℤ) ≤ (p : ℤ)
  omega

/-- Projection from the truncation through p onto its highest cell. -/
abbrev projection (p : ℕ) : obj p X ⟶ layer X p :=
  (obj p X).topProj (Fin.last p) (lastDegree X p)

theorem inc_projection (p : ℕ) : inc X (Nat.le_succ p) ≫ projection X p = 0 := by
  cases p with
  | zero => exact @Subsingleton.elim (Cell.empty C ⟶ layer X 0) _ _ _
  | succ p =>
    change incl X (Nat.le_succ p) ≫ projection X (p + 1) = 0
    apply Cell.Hom.ext
    intro i j
    rw [(incl_spot X _ i).post]
    erw [ZArrow.id_comp]
    exact ZArrow.delta_of_ne _ (show index (Nat.le_succ p) i ≠ Fin.last (p + 1) by
      intro e
      have eq := congrArg Fin.val e
      rw [index_val, Fin.val_last] at eq
      omega)

theorem projection_last (p : ℕ) {n : ℤ} (x : ((layer X p).coh P).E n) (q : ℤ) :
    ((Cell.pull P (projection X p)).f n x).val (Fin.last p) q = x.val () q := by
  rw [((obj p X).topProj_spot _ (lastDegree X p) ()).toRow.val_pull]
  erw [ZArrow.act_of, op_id, P.map_id]
  rfl

theorem projection_earlier (p : ℕ) {n : ℤ} (x : ((layer X p).coh P).E n)
    (i : Fin (p + 1)) (hi : i ≠ Fin.last p) (q : ℤ) :
    ((Cell.pull P (projection X p)).f n x).val i q = 0 := by
  rw [Cell.val_pull]
  exact Finset.sum_eq_zero fun j _ => by
    rw [Cell.topProj_f, ZArrow.delta_of_ne _ hi, map_zero]
    rfl

theorem vanishes_earlier (p : ℕ) {n : ℤ} (x : ((obj p X).coh P).E n)
    (hx : (Cell.pull P (inc X (Nat.le_succ p))).f n x = 0)
    (i : Fin (p + 1)) (hi : i ≠ Fin.last p) (q : ℤ) : x.val i q = 0 := by
  cases p with
  | zero => exact (hi (Fin.ext (by rw [Fin.val_last]; omega))).elim
  | succ p =>
    have hv : i.val < p + 1 := by
      have := mt Fin.ext hi
      rw [Fin.val_last] at this
      omega
    let j : Fin (p + 1) := ⟨i.val, hv⟩
    change x.val (index (Nat.le_succ p) j) q = _
    change (Cell.pull P (incl X (Nat.le_succ p))).f n x = 0 at hx
    rw [← val_pull_incl P X (Nat.le_succ p) x j q, hx]
    rfl

/-- A new simplicial level contributes exactly the kernel of restriction. -/
theorem shortExact (p : ℕ) :
    Cx.ShortExact (Cell.pull P (projection X p)) (Cell.pull P (inc X (Nat.le_succ p))) where
  inj n x y h := by
    apply Cell.coh_ext
    intro i q
    cases i
    rw [← projection_last, ← projection_last, h]
  surj n := by
    cases p with
    | zero => exact fun x => ⟨0, @Subsingleton.elim (((Cell.empty C).coh P).E n) _ _ _⟩
    | succ p => exact surjective_pull_f P X (Nat.le_succ p) n
  exact n x := by
    constructor
    · intro hx
      refine ⟨⟨fun _ => x.val (Fin.last p), fun u q hq => x.supp (Fin.last p) q ?_⟩, ?_⟩
      · simpa [layer] using hq
      apply Cell.coh_ext
      intro i q
      by_cases hi : i = Fin.last p
      · subst i
        rw [projection_last]
      · rw [projection_earlier _ _ _ _ _ hi, vanishes_earlier P X p x hx i hi]
    · rintro ⟨y, rfl⟩
      erw [← AddMonoidHom.comp_apply, ← Cx.comp_f, ← Cell.pull_comp, inc_projection,
        Cell.pull_zero]
      rfl

/-- The cone projects to its newest level. -/
abbrev pieceProjection (p : ℕ) : piece X p ⟶ layer X p :=
  Cell.coneDesc _ _ (inc_projection X p)

/-- This comparison is a quasi-isomorphism for every cochain theory. -/
theorem qiso_pieceProjection (p : ℕ) : (Cell.pull P (pieceProjection X p)).Qiso :=
  qiso_coneDesc P _ _ (inc_projection X p) (shortExact P X p)

end StackMHS.Weights.SimplicialTower
