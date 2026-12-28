module

import StackMHS.Boundary.OrderedFullChains

open AlgebraicGeometry CategoryTheory StackMHS.Boundary NCAtlas

#check Ordered.fullPower
#check Ordered.fullChartMap
#check Ordered.includeDistinct
#check finite_branchMap
#check unramified_branchMap
#check finite_overlapMap
#check unramified_overlapMap
#check fullBoundary
#check fullProjection
#check fullDiagram_branches
#check fullProjection_pull
#check boundaryInclusion
#check boundaryInclusion_injective
#check fullBoundary_swap
#check fullBoundary_generator_zero
#check boundaryChainsIso
#check boundaryCochainsIso
#check boundaryOrdinaryIso

#print axioms finite_branchMap
#print axioms unramified_branchMap
#print axioms finite_overlapMap
#print axioms unramified_overlapMap
#print axioms fullDiagram_branches
#print axioms fullProjection_pull
#print axioms boundaryInclusion_chartProjection
#print axioms boundaryInclusion_injective
#print axioms fullBoundary_swap
#print axioms fullBoundary_generator_zero
#print axioms boundaryChainsIso
#print axioms boundaryCochainsIso
#print axioms boundaryCochainsIso_hom
#print axioms boundaryOrdinaryIso

universe u

variable {S : Scheme.{u}} (A : NCAtlas S)

example : IsFinite A.overlapMap ∧ Unramified A.branchMap :=
  ⟨inferInstance, inferInstance⟩

/-- The component map on signed chain generators is the geometric inclusion. -/
example (n : ℕ) (x : (Ordered.ofNormalization A.branchMap).Cell n) :
    A.boundaryChainsIso.hom.f n (A.boundary.generator (A.chartProjection.app n x)) =
      A.fullBoundary.generator (A.fullProjection.app n (Ordered.includeComponents A.branchMap n x)) :=
  A.boundaryInclusion.onChains_generator _

/-- Restriction to distinct tuples induces the desired map in cohomology. -/
example (n : ℕ) : IsIso (HomologicalComplex.homologyMap A.boundaryInclusion.cochainsMap n) := by
  rw [← boundaryCochainsIso_hom]
  exact (HomologicalComplex.homologyMapIso A.boundaryCochainsIso n).isIso_hom

example : QuasiIso A.fullBoundary.inclusion := A.fullDiagram.quasiIso_inclusion
