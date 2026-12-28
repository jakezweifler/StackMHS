module

import StackMHS.Boundary.OrderedFullFinite

open AlgebraicGeometry StackMHS.Boundary NCAtlas

#check Ordered.finite_fullPower
#check finite_fullBoundary
#check finite_boundary
#check finite_boundary_chains
#check finite_boundary_cochains
#check finite_boundary_homology
#check finite_boundary_cohomology
#print axioms Ordered.finite_fullPower
#print axioms finite_fullBoundary
#print axioms finite_boundary
#print axioms finite_boundary_chains
#print axioms finite_boundary_cochains
#print axioms finite_boundary_homology
#print axioms finite_boundary_cohomology

example {S : Scheme} (A : NCAtlas S) [AlgebraicGeometry.IsNoetherian A.groupoid.objects.left]
    (n : ℕ) : Finite (A.boundary.Cell n) ∧ Finite (A.fullBoundary.Cell n) :=
  ⟨inferInstance, inferInstance⟩
