module

public import StackMHS.Descent.TrisimplicialSquares

/-!
# Descent from a cube to a rectangle

Descent for the innermost augmented diagrams at each pair of indices
implies descent from the total cube to the outer rectangle, with the
same cutoff as for ordinary simplicial cohomology. In particular there
is no common augmentation target in this statement.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe u v
namespace StackMHS.Descent.Trisimplicial

open Bisimplicial (change changeAug changeExchange)
open SimplicialCell (stableLevel stableLevel_le)

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)

/-- Descent after totalizing any nonnegatively graded finite cell of
augmented rows. Only three adjacent cohomological diagonals are used. -/
theorem bijective_total_augmentation (A : Cell (SimplicialObject.Augmented C))
    (hA : ∀ i, 0 ≤ A.deg i) {n : ℕ} (ha : a < (n : ℤ))
    (h : ∀ i q, a - 1 - A.deg i ≤ q → q ≤ a + 1 - A.deg i →
      Function.Bijective (SimplicialBetti.comparisonS F R q (A.X i))) :
    Function.Bijective (Cell.pullS F R a
      (Totalization.mapTrans A (Bisimplicial.rowAugmentation C n))) := by
  apply Totalization.bijective_pull_mapTrans (via F R) A (Bisimplicial.rowAugmentation C n) a
  · intro i
    have := hA i
    exact (SimplicialBetti.bijective_pullS_augmentation F R (a - 1 - A.deg i)
      (A.X i) (m := n) (by omega) (h i _ le_rfl (by omega))).2
  · intro i
    have := hA i
    exact SimplicialBetti.bijective_pullS_augmentation F R (a - A.deg i)
      (A.X i) (m := n) (by omega) (h i _ (by omega) (by omega))
  · intro i
    have := hA i
    exact SimplicialBetti.injective_pullS_augmentation F R (a + 1 - A.deg i)
      (A.X i) (m := n) (by omega) (h i _ (by omega) le_rfl)

/-- Forgetting the final augmented direction induces a cohomology
isomorphism when the given augmented rows satisfy descent. -/
theorem bijective_omitLast (Y : Grid C) {n : ℕ} (ha : a < (n : ℤ))
    (h : ∀ i j : ℕ, ∀ q : ℤ,
      Function.Bijective (SimplicialBetti.comparisonS F R q ((Y _⦋i⦌) _⦋j⦌))) :
    Function.Bijective (Cell.pullS F R a (omitLast n Y)) := by
  rw [omitLast, Cell.pullS_comp]
  have hn (i : (Bisimplicial.obj n n Y).ι) : 0 ≤ (Bisimplicial.obj n n Y).deg i := by
    change 0 ≤ (i.1.val : ℤ) + i.2.val
    omega
  exact (bijective_total_augmentation F R a (Bisimplicial.obj n n Y) hn ha
    (fun i q _ _ => h i.1.val i.2.val q)).comp
      (Cell.pullS_bijective_of_isIso F R a (Bisimplicial.changeIso point n n Y).hom)

section Schemes

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ) (Y : Grid (SFT S))
    (p : ℕ → ℕ → Arrow (SFT S))

/-- Cube descent for surjective étale Čech covers in the last direction. -/
theorem bijective_omitLast_etale [∀ i j, Surjective (p i j).hom.hom]
    [∀ i j, Etale (p i j).hom.hom]
    (e : ∀ i j : ℕ, (Y _⦋i⦌) _⦋j⦌ ≅ (p i j).augmentedCechNerve) :
    Function.Bijective (Cell.pullS (SFT.anFunctor s) R a (omitLast (stableLevel 0 a) Y)) :=
  bijective_omitLast _ R a Y
    (by have := (stableLevel_le (b := 0) (a := a)).mp (le_refl _); omega)
    fun i j q => SchemeDescent.bijective_of_etale s R q _ (p i j) (e i j)

/-- Cube descent for surjective smooth Čech covers in the last direction. -/
theorem bijective_omitLast_smooth [∀ i j, Surjective (p i j).hom.hom]
    [∀ i j, Smooth (p i j).hom.hom]
    (e : ∀ i j : ℕ, (Y _⦋i⦌) _⦋j⦌ ≅ (p i j).augmentedCechNerve) :
    Function.Bijective (Cell.pullS (SFT.anFunctor s) R a (omitLast (stableLevel 0 a) Y)) :=
  bijective_omitLast _ R a Y
    (by have := (stableLevel_le (b := 0) (a := a)).mp (le_refl _); omega)
    fun i j q => SchemeDescent.bijective_of_smooth s R q _ (p i j) (e i j)

end Schemes

/-- Equalities in two rectangles imply equality in the third, verified by
pulling back to a common cube. Only the projection to the third rectangle
needs to detect equality. -/
theorem triangle {P B Q Q' X Z Y W : Cell C}
    (px : X ⟶ P) (x : X ⟶ Q) (bz : Z ⟶ B) (z : Z ⟶ Q')
    (py : Y ⟶ P) (by' : Y ⟶ B) (q : Q ⟶ Q')
    (wx : W ⟶ X) (wz : W ⟶ Z) (wy : W ⟶ Y)
    (hp : wx ≫ px = wy ≫ py)
    (hb : wz ≫ bz = wy ≫ by')
    (hq : wx ≫ x ≫ q = wz ≫ z)
    (hw : Function.Injective (Cell.pullS F R a wy))
    (u : P.HS F R a) (v : B.HS F R a) (t : Q'.HS F R a)
    (hx : Cell.pullS F R a px u = Cell.pullS F R a x (Cell.pullS F R a q t))
    (hz : Cell.pullS F R a bz v = Cell.pullS F R a z t) :
    Cell.pullS F R a py u = Cell.pullS F R a by' v := by
  apply hw
  rw [← Cell.pullS_comp_apply, ← Cell.pullS_comp_apply, ← hp, ← hb,
    Cell.pullS_comp_apply, Cell.pullS_comp_apply, hx, hz, ← Cell.pullS_comp_apply F R a x,
    ← Cell.pullS_comp_apply, ← Cell.pullS_comp_apply, hq]

/-- Transfer is characterized by equality on each pair rectangle. -/
theorem transfer_eq (X Z : Rows C) (e : (X ⋙ drop).flip ≅ Z ⋙ drop)
    (hx : Function.Bijective (Bisimplicial.comparisonS F R a X))
    (hz : Function.Bijective (Bisimplicial.comparisonS F R a Z))
    (y : SimplicialBetti.HS F R (Z ⋙ point) a) :
    Cell.pullS F R a (Bisimplicial.augmentation X (stableLevel 0 a) (stableLevel 0 a))
      (Bisimplicial.transferS X Z e F R a hx hz y) =
    Cell.pullS F R a (Bisimplicial.toSecond (stableLevel 0 a) X Z e) y :=
  (Bisimplicial.comparisonS_transferS X Z e F R a hx hz y).trans
    (Cell.pullS_comp_apply F R a (Bisimplicial.commonIso (stableLevel 0 a) X Z e).hom
      (Bisimplicial.augmentation Z (stableLevel 0 a) (stableLevel 0 a)) y).symm

end StackMHS.Descent.Trisimplicial
