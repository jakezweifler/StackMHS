module

import StackMHS.Boundary.FamilyComparison
import StackMHS.Geometry.Mixed

/-! The signed comparison on any finite closed cover, using the geometric assembly. -/

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti

#check @ClosedFamily.branches
#check @ClosedFamily.reindex_face
#check @ClosedFamily.vertex_cycles
#check @ClosedFamily.relativeOne
#check @ClosedFamily.compactWeightZeroEquiv
#check @ClosedFamily.comparison_surjective
#check @ClosedFamily.topWeightEquiv

#print axioms ClosedFamily.orderedMap_comp
#print axioms ClosedFamily.finite_chains
#print axioms ClosedFamily.shift_d
#print axioms ClosedFamily.shiftIso
#print axioms ClosedFamily.restrictZero_comparisonS
#print axioms ClosedFamily.level_surjective
#print axioms ClosedFamily.vertex_injective
#print axioms ClosedFamily.d_zero
#print axioms ClosedFamily.d_vertex
#print axioms ClosedFamily.vertex_cycles
#print axioms ClosedFamily.augmentationKernel
#print axioms ClosedFamily.vertexQuotient
#print axioms ClosedFamily.vertexClass_surjective
#print axioms ClosedFamily.vertexClass_ker
#print axioms ClosedFamily.signedIso
#print axioms ClosedFamily.relativeZero
#print axioms ClosedFamily.relativeOne
#print axioms ClosedFamily.relativeEquiv
#print axioms ClosedFamily.reducedWeightZeroEquiv
#print axioms ClosedFamily.reducedWeightZeroEquiv_vertex
#print axioms ClosedFamily.compactWeightZeroEquiv
#print axioms ClosedFamily.compactWeightZeroEquiv_vertex
#print axioms ClosedFamily.comparison_eval
#print axioms ClosedFamily.comparison_surjective
#print axioms ClosedFamily.comparison_ker
#print axioms ClosedFamily.topWeightEquiv
#print axioms ClosedFamily.comparison_factorization

noncomputable section

namespace StackMHS.Boundary.Tests

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K} (A : Compactification U)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π]

/-- No condition on intersections is needed for compact degree one. -/
def generalVertices {ι : Type} [Finite ι] (D : ClosedFamily A.boundary ι) :
    reducedCohomology (D.branches (Sp.pt s) A.inclusion).chains 0 (by decide) ≃ₗ[ℚ]
      (Compactified.supports s A 1).str.W 0 :=
  (D.signedIso (Sp.pt s) A.inclusion 1).toLinearEquiv.trans
    ((D.relativeOne s A.inclusion).trans (Compactified.weightEquiv s A 1 0).symm)

/-- The empty boundary test covers the reduced degree −1 convention. -/
def emptyBoundary (D : ClosedFamily A.boundary (Fin 0)) :
    reducedCohomology (D.branches (Sp.pt s) A.inclusion).chains (-1) (by decide) ≃ₗ[ℚ]
      (Compactified.supports s A 0).str.W 0 :=
  (D.signedIso (Sp.pt s) A.inclusion 0).toLinearEquiv.trans
    ((D.relativeZero s A.inclusion).trans (Compactified.weightEquiv s A 0 0).symm)

/-- Degree two classes are represented by functions on triple intersections. -/
def tripleIntersections (D : ClosedFamily A.boundary (Fin 3)) (sm : D.SmoothIntersections) :
    reducedCohomology (D.branches (Sp.pt s) A.inclusion).chains 2 (by decide) ≃ₗ[ℚ]
      (Compactified.supports s A 3).str.W 0 :=
  D.compactWeightZeroEquiv s A sm 2 (by decide)

#check @generalVertices
#check @emptyBoundary
#check @tripleIntersections
#print axioms generalVertices
#print axioms emptyBoundary
#print axioms tripleIntersections

end StackMHS.Boundary.Tests
