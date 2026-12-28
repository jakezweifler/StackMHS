module

import StackMHS.Boundary.Poincare

open AlgebraicGeometry CategoryTheory StackMHS StackMHS.Betti StackMHS.Boundary
open OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti

#check @ClosedFamily.strataPoincareComparison_surjective
#check @ClosedFamily.LabelAction.orbitPoincareComparison_surjective
#print axioms Compactified.boundaryPairing
#print axioms Compactified.boundaryPairing_perfect
#print axioms Compactified.boundaryPairing_invariant
#print axioms ClosedFamily.strataPoincareComparison
#print axioms ClosedFamily.strataPoincareComparison_surjective
#print axioms ClosedFamily.LabelAction.orbitPoincareComparison
#print axioms ClosedFamily.LabelAction.orbitPoincareComparison_projection
#print axioms ClosedFamily.LabelAction.orbitPoincareComparison_surjective

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) {ι : Type} [Finite ι] (D : ClosedFamily A.boundary ι)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

/-- In degree −1, the source is the top cohomology of the open scheme. -/
example (d : ℕ) (hd : ∀ x : U.X, U.π.rdim x = d) :
    Function.Surjective (D.strataPoincareComparison s A sm d (-1) (by decide)) :=
  D.strataPoincareComparison_surjective s A sm d (-1) (by decide) hd

/-- On a curve, invariant H¹ maps onto degree zero of the orbit complex. -/
example {G : Type} [Group G] [Finite G] (a : G →* End U)
    (b : D.LabelAction A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    (hd : ∀ x : U.X, U.π.rdim x = 1) :
    ∀ y : reducedHomology (b.orbitComplex (Sp.pt s)).chains 0 (by decide),
      ∃ x : (singularAction s 1 a).invariants,
        b.orbitPoincareComparison s A a e sm 1 0 (by decide) x = y :=
  b.orbitPoincareComparison_surjective s A a e sm 1 0 (by decide) hd
