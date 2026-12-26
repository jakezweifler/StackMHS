import StackMHS.Descent.SimplicialBetti

/-! Run via `lake env lean tests/SimplicialBetti.lean`. -/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialBetti
open scoped TensorProduct

#check @compareS
#check @compareS_natural
#check @finite_HB
#check @isBaseChange_HB
#check @complexification_natural
#print axioms via_nonnegative
#print axioms qisoLE_singular
#print axioms pullS_comp
#print axioms compareS
#print axioms compareS_natural
#print axioms compareS_trans
#print axioms singularFunctor
#print axioms HS_vanish_negative
#print axioms finite_HB
#print axioms isBaseChange_HB
#print axioms compareB_castB
#print axioms complexification_natural

example (X : SimplicialObject TopCat.{0}) : Subsingleton (HS (𝟭 TopCat) ℚ X (-1)) :=
  HS_vanish_negative _ _ X (by decide)

example (X : SimplicialObject TopCat.{0}) :
    Function.Bijective (Cell.pullS (𝟭 TopCat) ℚ 0
      (StackMHS.Descent.SimplicialCell.incl X (show 1 ≤ 3 by decide))) :=
  (compareS (𝟭 TopCat) ℚ X (show (0 : ℤ) < (3 : ℕ) by decide)).bijective

variable {S : Scheme.{0}} (s : S.pt ℂ) (X Y : SimplicialObject (SFT S))

example (a : ℤ) : FiniteDimensional ℚ (HB s ℚ X a) :=
  finite_HB s X a

example (f : X ⟶ Y) (y : HB s ℚ Y 2) :
    complexification s X 2 ((1 : ℂ) ⊗ₜ[ℚ] pullB s ℚ 2 f y) =
      pullB s ℂ 2 f (complexification s Y 2 ((1 : ℂ) ⊗ₜ[ℚ] y)) := by
  rw [complexification_tmul, one_smul, complexification_tmul, one_smul, castB_natural]
