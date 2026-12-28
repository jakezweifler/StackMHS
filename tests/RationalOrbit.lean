module

import StackMHS.Boundary.RationalOrbit
import StackMHS.Geometry.Mixed

open AlgebraicGeometry CategoryTheory StackMHS StackMHS.Betti StackMHS.Boundary
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti

#check @mapOfPairing_invariants_surjective
#check @ClosedFamily.rationalStrataComparison_surjective
#check @ClosedFamily.LabelAction.rationalOrbitComparison_surjective
#print axioms mapOfPairing_invariants_surjective
#print axioms ClosedFamily.rationalStrataComparison
#print axioms ClosedFamily.rationalStrataComparison_eval
#print axioms ClosedFamily.rationalStrataComparison_surjective
#print axioms ClosedFamily.rationalStrataComparison_eq
#print axioms ClosedFamily.LabelAction.orbitSupportInclusion
#print axioms ClosedFamily.LabelAction.rationalOrbitComparison
#print axioms ClosedFamily.LabelAction.rationalOrbitComparison_eval
#print axioms ClosedFamily.LabelAction.rationalOrbitComparison_projection
#print axioms ClosedFamily.LabelAction.rationalOrbitComparison_eq
#print axioms ClosedFamily.LabelAction.rationalOrbitComparison_surjective

open Compactified (supports supportAction)

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) {ι : Type} [Finite ι] (D : ClosedFamily A.boundary ι)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

include sm in
/-- The augmentation is included. In complementary degree 2d, evaluation
against supported degree zero computes reduced degree -1. -/
example (d : ℕ) (p : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - (-1) - 1) →ₗ[ℚ]
    supports s A 0 →ₗ[ℚ] ℚ) (hp : p.IsPerfPair) :
    Function.Surjective (D.rationalStrataComparison s A sm d (-1) (by decide) p) :=
  D.rationalStrataComparison_surjective s A sm d (-1) (by decide) p hp

/-- A surface calculation requiring only the rational bilinear data. -/
example {G : Type} [Group G] [Finite G] (a : G →* End U)
    (b : D.LabelAction A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    (p : cohom ℚ (U.pt (Sp.pt s)) 2 →ₗ[ℚ] supports s A 2 →ₗ[ℚ] ℚ)
    (he : ∀ g x y, p (singularAction s 2 a g x) (supportAction s A a 2 g y) = p x y)
    (hp : p.IsPerfPair) :
    ∀ y : reducedHomology (b.orbitComplex (Sp.pt s)).chains 1 (by decide),
      ∃ x : (singularAction s 2 a).invariants,
        b.rationalOrbitComparison s A a e sm 2 1 (by decide) p x = y :=
  b.rationalOrbitComparison_surjective s A a e sm 2 1 (by decide) p he hp
