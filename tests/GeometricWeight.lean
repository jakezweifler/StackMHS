module

import StackMHS.Hodge.GeometricWeight

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

#check @ZigComparison.assembled
#print axioms ZigComparison.assembled

namespace StackMHS.Betti

#check @sheafEquiv
#check @complexifyHB_weight
#check @weightFunctor
#check @weightConnecting
#print axioms sheafEquiv
#print axioms sheafEquiv_pullB
#print axioms sheafEquiv_δB
#print axioms complexifyHB_weight
#print axioms mem_complexifyHB_weight
#print axioms conjugate_mem_weight
#print axioms weightFunctor
#print axioms weightConnecting

variable {K : Type} [Field K] (s : K →+* ℂ) (i w : ℤ) (X Y : Cell (SchFT K))

/-- Each weight level is finite over ℚ. -/
example : FiniteDimensional ℚ (X.W s ℚ i w) := inferInstance

/-- Forgetting the weight restriction gives actual pullback. -/
example (f : X ⟶ Y) (x : Y.W s ℚ i w) :
    (X.W s ℚ i w).subtype (((weightFunctor s i w).map f.op).hom x) =
      Cell.pullB (Sp.pt s) ℚ i f x := rfl

/-- Rational weight membership can be tested after change of coefficients. -/
example (x : X.HB (Sp.pt s) ℚ i) :
    X.castB (Sp.pt s) i ℚ ℂ x ∈ X.W s ℂ i w ↔ x ∈ X.W s ℚ i w :=
  Cell.castB_mem_W_iff (R := ℚ) (S := ℂ) (X := X) (s := s) (i := i) (w := w) x

end StackMHS.Betti
