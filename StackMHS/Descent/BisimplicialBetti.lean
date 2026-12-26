module

public import StackMHS.Descent.Bisimplicial
public import StackMHS.Descent.Scheme

/-!
# Descent by rows for bisimplicial diagrams

The pullback to a finite rectangle induces an isomorphism in degree a
when every augmented row satisfies singular descent and the inner cutoff
exceeds a. For the stable comparison both cutoffs can be max(0, a + 1).
At the last diagonal in the dévissage argument only injectivity is needed.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialCell (stableLevel stableLevel_le)
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe u v

namespace StackMHS.Descent

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)

namespace SimplicialBetti

open SimplicialCell (incl augmentation incl_augmentation injective_pull_H)

variable (X : SimplicialObject.Augmented C) {m : ℕ}

/-- Descent through any sufficiently long finite truncation. -/
theorem bijective_pullS_augmentation (ha : a < (m : ℤ))
    (h : Function.Bijective (comparisonS F R a X)) :
    Function.Bijective (Cell.pullS F R a (augmentation X m)) := by
  have e : Cell.pullS F R a (augmentation X m) =
      (compareS F R X.left ha).symm.toLinearMap.comp
        ((comparisonS F R a X).comp (Cell.singleS F R a X.right).toLinearMap) := by
    ext x
    apply (compareS F R X.left ha).injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    rw [← compareS_comparisonS F R a X ha, LinearEquiv.symm_apply_apply]
  rw [e]
  exact (compareS F R X.left ha).symm.bijective.comp
    (h.comp (Cell.singleS F R a X.right).bijective)

/-- At the last cutoff the comparison is still injective. -/
theorem injective_pullS_augmentation (ha : a ≤ (m : ℤ))
    (h : Function.Bijective (comparisonS F R a X)) :
    Function.Injective (Cell.pullS F R a (augmentation X m)) := by
  have ht := injective_pull_H (via F R) X.left (via_nonnegative F R X.left)
    (Nat.le_succ m) (a := a) (by omega)
  rw [← incl_augmentation X (Nat.le_succ m), Cell.pullS_comp]
  exact ht.comp (bijective_pullS_augmentation F R a X (by omega) h).1

end SimplicialBetti

namespace Bisimplicial

variable (X : SimplicialObject (SimplicialObject.Augmented C))

/-- Finite comparison. Only the first n+1 rows occur in the hypothesis.
Each need only satisfy descent on the three adjacent diagonals. -/
theorem bijective_pullS_augmentation {n m : ℕ} (ha : a < (m : ℤ))
    (h : ∀ i : Fin (n+1), ∀ q : ℤ, a - 1 - i.val ≤ q → q ≤ a + 1 - i.val →
      Function.Bijective (SimplicialBetti.comparisonS F R q (X _⦋i.val⦌))) :
    Function.Bijective (Cell.pullS F R a (augmentation X n m)) := by
  have hb : Function.Bijective (Cell.pullS F R a
      (Totalization.mapTrans (SimplicialCell.obj n X) (rowAugmentation C m))) := by
    apply Totalization.bijective_pull_mapTrans (via F R) (SimplicialCell.obj n X)
      (rowAugmentation C m) a
    · intro i
      exact (SimplicialBetti.bijective_pullS_augmentation F R (a - 1 - i.val)
        (X _⦋i.val⦌) (m := m) (by omega) (h i _ le_rfl (by omega))).2
    · intro i
      exact SimplicialBetti.bijective_pullS_augmentation F R (a - i.val)
        (X _⦋i.val⦌) (m := m) (by omega) (h i _ (by omega) (by omega))
    · intro i
      exact SimplicialBetti.injective_pullS_augmentation F R (a + 1 - i.val)
        (X _⦋i.val⦌) (m := m) (by omega) (h i _ (by omega) le_rfl)
  rw [augmentation, Cell.pullS_comp, Cell.pullS_comp]
  exact (Cell.pullS_bijective_of_isIso F R a
    (precompIso drop (SimplicialCell.functor C m) X n).hom).comp
      (hb.comp (Cell.pullS_bijective_of_isIso F R a (singleIso point X n).hom))

/-- Cohomology of the stable square, both simplicial directions truncated
at a+1, or at zero for negative a. -/
abbrev HS (Y : SimplicialObject (SimplicialObject C)) (a : ℤ) : AddCommGrpCat.{0} :=
  (obj (stableLevel 0 a) (stableLevel 0 a) Y).HS F R a

/-- Pullback on the cohomology of the stable square. -/
def pullS {Y Z : SimplicialObject (SimplicialObject C)} (f : Y ⟶ Z) :
    HS F R Z a →ₗ[R] HS F R Y a :=
  Cell.pullS F R a (map (stableLevel 0 a) (stableLevel 0 a) f)

@[simp] theorem pullS_id (Y : SimplicialObject (SimplicialObject C)) :
    pullS F R a (𝟙 Y) = LinearMap.id := by
  rw [pullS, map_id, Cell.pullS_id]

@[simp] theorem pullS_comp {Y Z W : SimplicialObject (SimplicialObject C)}
    (f : Y ⟶ Z) (g : Z ⟶ W) :
    pullS F R a (f ≫ g) = (pullS F R a f).comp (pullS F R a g) := by
  rw [pullS, map_comp, Cell.pullS_comp]
  rfl

/-- Pullback from the augmented column to the full rectangle. -/
def comparisonS : SimplicialBetti.HS F R (X ⋙ point) a →ₗ[R] HS F R (X ⋙ drop) a :=
  Cell.pullS F R a (augmentation X (stableLevel 0 a) (stableLevel 0 a))

theorem comparisonS_natural {X X' : SimplicialObject (SimplicialObject.Augmented C)}
    (f : X ⟶ X') (x : SimplicialBetti.HS F R (X' ⋙ point) a) :
    pullS F R a (Functor.whiskerRight f drop) (comparisonS F R a X' x) =
      comparisonS F R a X (SimplicialBetti.pullS F R a (Functor.whiskerRight f point) x) := by
  rw [comparisonS, comparisonS, pullS, SimplicialBetti.pullS, ← Cell.pullS_comp_apply,
    ← Cell.pullS_comp_apply, augmentation_natural]

/-- Termwise descent implies descent on the simplicial cohomology groups. -/
theorem bijective_comparisonS
    (h : ∀ i : ℕ, ∀ q : ℤ, Function.Bijective (SimplicialBetti.comparisonS F R q (X _⦋i⦌))) :
    Function.Bijective (comparisonS F R a X) :=
  bijective_pullS_augmentation F R a X (n := stableLevel 0 a) (m := stableLevel 0 a)
    (by have := stableLevel_le (b := 0) (a := a) |>.mp (le_refl _); omega)
    (fun i q _ _ => h i.val q)

section Schemes

variable {S : Scheme.{0}} (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ)
  (Y : SimplicialObject (SimplicialObject.Augmented (SFT S)))
  (p : ℕ → Arrow (SFT S))

/-- Scheme-level Čech descent by rows. No choice of compatible sections
on different rows is needed. -/
theorem bijective_of_cech (e : ∀ i : ℕ, Y _⦋i⦌ ≅ (p i).augmentedCechNerve)
    (h : ∀ i, CechZero.HasLocalSections ((SFT.anFunctor s).map (p i).hom)) :
    Function.Bijective (comparisonS (SFT.anFunctor s) R a Y) :=
  bijective_comparisonS _ R a Y fun i q =>
    SchemeDescent.bijective_of_cech s R q _ (p i) (e i) (h i)

/-- Descent for a bisimplicial diagram of surjective étale Čech nerves. -/
theorem bijective_of_etale [∀ i, Surjective (p i).hom.hom] [∀ i, Etale (p i).hom.hom]
    (e : ∀ i : ℕ, Y _⦋i⦌ ≅ (p i).augmentedCechNerve) :
    Function.Bijective (comparisonS (SFT.anFunctor s) R a Y) :=
  bijective_comparisonS _ R a Y fun i q =>
    SchemeDescent.bijective_of_etale s R q _ (p i) (e i)

/-- Descent for a bisimplicial diagram of surjective smooth Čech nerves. -/
theorem bijective_of_smooth [∀ i, Surjective (p i).hom.hom] [∀ i, Smooth (p i).hom.hom]
    (e : ∀ i : ℕ, Y _⦋i⦌ ≅ (p i).augmentedCechNerve) :
    Function.Bijective (comparisonS (SFT.anFunctor s) R a Y) :=
  bijective_comparisonS _ R a Y fun i q =>
    SchemeDescent.bijective_of_smooth s R q _ (p i) (e i)

end Schemes

end StackMHS.Descent.Bisimplicial
