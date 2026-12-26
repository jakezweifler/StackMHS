import StackMHS.Hodge.SchemeZero

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti

#check @Betti.AnRegular.assembled
#check @Cell.HBFinite.assembled
#check @StackMHS.Betti.finite_HB
#check @StackMHS.Betti.isBaseChange_HB
#check @StackMHS.Betti.finitePathComponents
#check @StackMHS.Betti.compareH0_natural
#print axioms Betti.AnRegular.assembled
#print axioms Cell.HBFinite.assembled
#print axioms StackMHS.Betti.finite_HB
#print axioms StackMHS.Betti.isBaseChange_HB
#print axioms StackMHS.Betti.finitePathComponents
#print axioms StackMHS.Betti.singleH0_pure

section

variable {S : Scheme.{0}} (s : S.pt ℂ) (A : SFT S) (X : Cell (SFT S)) (i : ℤ)

example : FiniteDimensional ℚ (X.HB s ℚ i) := inferInstance
example : IsBaseChange ℂ (X.castB s i ℚ ℂ) := StackMHS.Betti.isBaseChange_HB X s i
example : Finite (ZerothHomotopy (A.pt s)) := inferInstance
example : (StackMHS.Betti.singleH0 s A).IsPure 0 := StackMHS.Betti.singleH0_pure _ _

end
