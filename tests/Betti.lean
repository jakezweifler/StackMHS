import StackMHS

/-! Public singular cohomology, scheme and pair interfaces. -/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti

#check @Cell.HB
#check @Cell.castB_injective
#print Cell.HBFinite
#check @Cell.isBaseChange_castB
#check @Cell.singleS
#check @Cell.pairS
#check @StackMHS.Betti.h0_pure
#check @StackMHS.Betti.constants_constantValue
#print axioms Cell.castB_injective
#print axioms Cell.singleS
#print axioms Cell.pairS
#print axioms Cell.pairS_δS
#print axioms Cell.exact_δS_pullS
#print axioms Cell.exact_pullS_pullS
#print axioms Cell.exact_pullS_δS
#print axioms exact_πH_pullH
#print axioms exact_pullH_δH
#print axioms exact_δH_πH
#print axioms cohom_subsingleton_contractible
#print axioms StackMHS.Betti.finiteH0
#print axioms StackMHS.Betti.h0_pure
#print axioms StackMHS.Betti.pullH0_comp
#print axioms StackMHS.Betti.constants_constantValue
#print axioms StackMHS.Betti.constantValue_constants
#print axioms StackMHS.Betti.pullH0_constants

example {S : Scheme.{0}} (s : S.pt ℂ) {X Y : Cell (SFT S)} (f : X ⟶ Y) (i : ℤ) :
    Function.Exact (Cell.pullS (SFT.anFunctor s) ℚ i f)
      (Cell.δS (SFT.anFunctor s) ℚ f (show i + 1 = i + 1 from rfl)) :=
  Cell.exact_pullS_δS _ _ f rfl

example : Subsingleton (cohom ℚ Unit 1) :=
  cohom_subsingleton_unit (by decide)

example : (StackMHS.Betti.h0 Unit).IsPure 0 := StackMHS.Betti.h0_pure _

example : (StackMHS.Betti.constantValue Unit).comp (StackMHS.Betti.constants Unit) =
    StackMHS.MHS.Hom.id (StackMHS.MHS.tate 0) :=
  StackMHS.Betti.constantValue_constants _

example : StackMHS.Betti.constants Unit 1 ≠ 0 := by
  change constEquiv Unit ℚ ℚ 1 ≠ 0
  exact (map_ne_zero_iff (constEquiv Unit ℚ ℚ) (constEquiv Unit ℚ ℚ).injective).mpr one_ne_zero

#check @StackMHS.Betti.singleH0_pure
#check @StackMHS.Betti.compareH0_natural
#print axioms Cell.singleB
#print axioms Cell.unitB
#print axioms Cell.pairB_δB
#print axioms StackMHS.Betti.singleH0_pure
#print axioms StackMHS.Betti.compareH0_natural
#print axioms StackMHS.Betti.fromH0_compareH0
#print axioms StackMHS.Betti.compareH0_fromH0

example {S : Scheme.{0}} (s : S.pt ℂ) :
    Cell.unitB s ℚ 1 ≠ 0 :=
  (map_ne_zero_iff (Cell.unitB s ℚ) (Cell.unitB s ℚ).injective).mpr one_ne_zero

example {S : Scheme.{0}} (s : S.pt ℂ) :
    (StackMHS.Betti.singleH0 s (SFT.base S)).IsPure 0 :=
  StackMHS.Betti.singleH0_pure _ _
