import StackMHS.Descent.BisimplicialStabilization

/-! Run via `lake env lean tests/BisimplicialStabilization.lean`. -/

open CategoryTheory
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.Bisimplicial

#check @incl
#check @bijective_pull_incl
#check @compareS
#check @compareS_comparisonS

#print axioms incl_trans
#print axioms incl_natural
#print axioms incl_transpose
#print axioms incl_augmentation
#print axioms bijective_outer
#print axioms bijective_inner
#print axioms bijective_pull_incl
#print axioms compareS
#print axioms compareS_natural
#print axioms compareS_trans
#print axioms compareS_comparisonS

noncomputable section

variable (Y : SimplicialObject (SimplicialObject TopCat.{0}))

/-- The (4,7)-rectangle and the minimal (4,4)-square compute the same H³. -/
example :
    (obj 4 7 Y).HS (𝟭 TopCat) ℤ 3 ≃ₗ[ℤ] HS (𝟭 TopCat) ℤ Y 3 :=
  compareS (𝟭 TopCat) ℤ Y (n := 4) (m := 7) (by decide) (by decide)

/-- Restriction from (9,8) to (4,7) followed by restriction to the stable
square is the direct comparison. -/
example (x : (obj 9 8 Y).HS (𝟭 TopCat) ℚ 3) :
    compareS (𝟭 TopCat) ℚ Y (n := 4) (m := 7) (a := 3) (by decide) (by decide)
      (Cell.pullS (𝟭 TopCat) ℚ 3 (incl Y (show 4 ≤ 9 by decide) (show 7 ≤ 8 by decide)) x) =
    compareS (𝟭 TopCat) ℚ Y (n := 9) (m := 8) (a := 3) (by decide) (by decide) x :=
  compareS_trans (𝟭 TopCat) ℚ Y _ _ _ _ x

end
