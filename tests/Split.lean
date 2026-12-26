import StackMHS.Descent.Split
import StackMHS.Descent.CechZero

/-! Run via `lake env lean tests/Split.lean`. -/

open CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialCell StackMHS.Descent.SimplicialBetti

#check @stablePull_homotopy
#check @bijective_pull_augmentation
#check @comparisonS_natural
#check @splitCechEquivS
#print axioms CellHomotopy.pull
#print axioms ofSteps
#print axioms ofChainHomotopy
#print axioms ofSimplicialHomotopy
#print axioms stablePull_homotopy
#print axioms pullS_homotopy
#print axioms augmentation_natural
#print axioms contraction
#print axioms bijective_pull_augmentation
#print axioms comparisonS_natural
#print axioms compareS_comparisonS
#print axioms splitEquivS
#print axioms splitCechEquivS
#print axioms splitCechEquivS_natural

variable {E B : TopCat.{0}} (p : E ⟶ B) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B)

include hs in
example : Function.Bijective
    (comparisonS (𝟭 TopCat) ℚ 2 (Arrow.mk p).augmentedCechNerve) :=
  (splitCechEquivS (𝟭 TopCat) ℚ 2 (Arrow.mk p) ⟨s, hs⟩).bijective

private theorem restrict_comparison {C : Type*} [Category C] (F : C ⥤ TopCat.{0})
    (R : Type) [Ring R] (X : SimplicialObject.Augmented C)
    (x : cohom R (F.obj X.right) 0) :
    restrictZero F R X.left (comparisonS F R 0 X x) =
      Betti.pullH R (F.map (X.hom.app (Opposite.op (SimplexCategory.mk 0)))).hom 0 x := by
  change Cell.singleS F R 0 _
    (Cell.pullS F R 0 ((zeroIso X.left).hom ≫ incl X.left (show 0 ≤ 1 by decide))
      (Cell.pullS F R 0 (augmentation X 1) ((Cell.singleS F R 0 X.right).symm x))) = _
  rw [← Cell.pullS_comp_apply, Category.assoc, incl_augmentation, zeroIso_augmentation,
    Cell.singleS_pullS]
  exact congrArg _ ((Cell.singleS F R 0 X.right).apply_symm_apply x)

/-- For degree zero the comparison is the same as the one obtained
from the equalizer description. No splitting is needed for this equality. -/
example (x : cohom ℤ B 0) :
    comparisonS (𝟭 TopCat) ℤ 0 (Arrow.mk p).augmentedCechNerve x =
      CechZero.comparison p ℤ x := by
  apply restrictZero_injective (𝟭 TopCat) ℤ (CechZero.nerve p)
  rw [CechZero.restrictZero_comparison]
  exact restrict_comparison (𝟭 TopCat) ℤ (Arrow.mk p).augmentedCechNerve x

/-- The projection with fiber the real line satisfies integral descent
in every degree. -/
example (a : ℤ) :
    Function.Bijective (comparisonS (𝟭 TopCat) ℤ a
      (Arrow.mk (TopCat.ofHom (X := B × ℝ) (Y := B)
        ⟨Prod.fst, continuous_fst⟩)).augmentedCechNerve) := by
  let π : TopCat.of (B × ℝ) ⟶ B := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let σ : B ⟶ TopCat.of (B × ℝ) :=
    TopCat.ofHom ⟨fun b => (b, 0), continuous_id.prodMk continuous_const⟩
  exact (splitCechEquivS (𝟭 TopCat) ℤ a (Arrow.mk π) ⟨σ, rfl⟩).bijective
