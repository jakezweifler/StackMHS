module

import StackMHS.Boundary.FiniteQuotient
import StackMHS.Geometry.Mixed

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti

#print axioms rationalAverage_mk
#print axioms rationalAverage_orbit
#print axioms rationalAverage_natural
#print axioms MHS.Hom.pairing_average_right
#print axioms MHS.Hom.isPerfPair_invariantPairing
#print axioms GroupComplex.differential_mk
#print axioms GroupComplex.act_projection
#print axioms GroupComplex.split_projection
#print axioms GroupComplex.homology_average
#print axioms GroupComplex.homologyEquiv
#print axioms GroupComplex.projection_pull_fixed
#print axioms GroupComplex.projection_pull_split_pull
#print axioms GroupComplex.cohomologyEquiv
#print axioms ClosedFamily.LabelMap.toMap_comp
#print axioms ClosedFamily.LabelMap.stratumMap_base
#print axioms ClosedFamily.LabelMap.branches_apply
#print axioms ClosedFamily.LabelMap.strataChains_apply
#print axioms ClosedFamily.LabelMap.strataChains_collapse
#print axioms ClosedFamily.LabelAction.atElement_mul
#print axioms ClosedFamily.LabelAction.onChains_apply
#print axioms ClosedFamily.LabelAction.generator_translate
#print axioms ClosedFamily.LabelAction.generator_zero_of_odd
#print axioms ClosedFamily.LabelAction.boundary_generator
#print axioms ClosedFamily.LabelAction.quotientHomology
#print axioms ClosedFamily.LabelAction.quotientCohomology
#print axioms MHS.fixedWeightEquiv
#print axioms ClosedFamily.LabelAction.weight_equivariant
#print axioms ClosedFamily.LabelAction.quotientWeightZeroEquiv
#print axioms Compactified.fixedPairing_perfect
#print axioms ClosedFamily.LabelAction.comparison_eval
#print axioms ClosedFamily.LabelAction.comparison_projection
#print axioms ClosedFamily.LabelAction.comparison_surjective
#print axioms ClosedFamily.LabelAction.comparison_ker
#print axioms ClosedFamily.LabelAction.topWeightEquiv
#print axioms ClosedFamily.LabelAction.comparison_factorization

#check @ClosedFamily.LabelAction
#check @ClosedFamily.LabelAction.quotientWeightZeroEquiv
#check @Compactified.EquivariantPairing
#check @ClosedFamily.LabelAction.comparison_surjective
#check @ClosedFamily.LabelAction.topWeightEquiv

noncomputable section

namespace StackMHS.Boundary.Tests

open ClosedFamily

variable {K G : Type} [Field K] [Group G] [Finite G] (s : K →+* ℂ)
  {U : SchFT K} (A : Compactification U) (a : G →* CategoryTheory.End U)
  {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
  (b : D.LabelAction A.inclusion G)
  (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

/-- The quotient comparison with three labels or more does not assume a
  free action on the scheme or on its intersection complex. -/
def quotientTriangleClasses :
    reducedCohomology (b.quotientChains (Sp.pt s)) 2 (by decide) ≃ₗ[ℚ]
      (Compactified.fixedSupports s A a 3).str.W 0 :=
  b.quotientWeightZeroEquiv s A a e sm 2 (by decide)

/-- Dimension two and reduced degree one, with the Tate pairing as the
only duality datum. -/
theorem quotientSurfaceSurjection
    (p : MHS.Hom ((singularMHS s 2 U).tensor (Compactified.supports s A 2).str) (MHS.tate (-2)))
    (he : Compactified.EquivariantPairing s A a 2 1 p)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    Function.Surjective (b.comparison s A a e sm 2 1 (by decide) p) :=
  b.comparison_surjective s A a e sm 2 1 (by decide) p he hp

#check @quotientTriangleClasses
#check @quotientSurfaceSurjection
#print axioms quotientTriangleClasses
#print axioms quotientSurfaceSurjection

end StackMHS.Boundary.Tests
