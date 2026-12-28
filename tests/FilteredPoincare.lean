module

import StackMHS.Boundary.FilteredPoincare

noncomputable section

open AlgebraicGeometry CategoryTheory StackMHS StackMHS.Betti StackMHS.Boundary
open scoped StackMHS.Betti

#check @ClosedFamily.strataPoincareComparison_ker
#check @ClosedFamily.strataPoincareTopWeightEquiv
#check @ClosedFamily.LabelAction.orbitPoincareComparison_ker
#check @ClosedFamily.LabelAction.orbitPoincareTopWeightEquiv
#print axioms Compactified.boundaryPairingMHS
#print axioms Compactified.boundaryPairingMHS_curry
#print axioms Compactified.boundaryPairingMHS_perfect
#print axioms Compactified.boundaryPairingMHS_equivariant
#print axioms Compactified.poincareWeightTop
#print axioms Compactified.fixedPoincareWeightTop
#print axioms ClosedFamily.strataPoincareComparison_eq
#print axioms ClosedFamily.strataPoincareComparison_ker
#print axioms ClosedFamily.strataPoincareTopWeightEquiv
#print axioms ClosedFamily.strataPoincareComparison_factorization
#print axioms ClosedFamily.LabelAction.orbitPoincareComparison_eq
#print axioms ClosedFamily.LabelAction.orbitPoincareComparison_ker
#print axioms ClosedFamily.LabelAction.orbitPoincareTopWeightEquiv
#print axioms ClosedFamily.LabelAction.orbitPoincareComparison_factorization

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) {ι : Type} [Finite ι] (D : ClosedFamily A.boundary ι)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

/-- On a curve the degree-zero comparison kills exactly W₁ of H¹. -/
example (hd : ∀ x : U.X, U.π.rdim x = 1) :
    LinearMap.ker (D.strataPoincareComparison s A sm 1 0 (by decide)) = (schemeMHS s 1 U).W 1 :=
  D.strataPoincareComparison_ker s A sm 1 0 (by decide) hd

include sm in
/-- Signed orbit homology in degree zero computes the weight-two quotient. -/
example {G : Type} [Group G] [Finite G] (a : G →* End U)
    (b : D.LabelAction A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    (hd : ∀ x : U.X, U.π.rdim x = 1) :
    Filtered.Graded (singularInvariants s 1 a).W 2 ≃ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains 0 (by decide) :=
  b.orbitPoincareTopWeightEquiv s A a e sm 1 0 (by decide) hd
