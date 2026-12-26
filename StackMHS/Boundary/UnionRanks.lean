module

public import StackMHS.Boundary.UnionComparison

/-!
# The circuit rank of the boundary graph

The number of independent circuits in a graph is the number of edges
minus the number of vertices plus the component count. For a union of
two closed strata this counts the top weight classes in degree 2d − 2 of
the open scheme, under the explicit duality hypothesis. We write the rank
formula as a balance to avoid any convention about truncated subtraction.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti Module

namespace StackMHS.Boundary.BinaryClosedCover

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)

section Graph

variable {Z X : SchFT K} (C : BinaryClosedCover Z) (u : Z ⟶ X)

/-- The rank of the incidence matrix from exactness at the vertex term. -/
theorem incidence_balance :
    finrank ℚ (LinearMap.range (C.difference s 0).toLinearMap) + Nat.card (Paths s Z) =
      Nat.card (Paths s C.left) + Nat.card (Paths s C.right) := by
  have h := (C.difference s 0).toLinearMap.finrank_range_add_finrank_ker
  rw [(C.exact_restrict_difference s 0).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (C.restrict_injective s), finrank_prod,
    SmoothPair.h0_finrank, SmoothPair.h0_finrank, SmoothPair.h0_finrank] at h
  exact h

/-- The circuit rank via the signed cochains, including empty strata. -/
theorem graph_balance :
    finrank ℚ ((C.branches s u).cochains.homology 2) +
      (Nat.card (Paths s C.left) + Nat.card (Paths s C.right)) =
      Nat.card (Paths s C.overlap) + Nat.card (Paths s Z) := by
  have h := (C.edgeClass s u).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (C.edgeClass_surjective s u), finrank_top,
    C.edgeClass_ker, SmoothPair.h0_finrank] at h
  rw [← C.incidence_balance, ← add_assoc, h]

/-- The same formula for the first reduced homology of the graph. -/
theorem circuit_balance :
    finrank ℚ (reducedHomology (C.branches s u).chains 1 (by decide)) +
      (Nat.card (Paths s C.left) + Nat.card (Paths s C.right)) =
      Nat.card (Paths s C.overlap) + Nat.card (Paths s Z) := by
  let := C.finite_chains s u 2
  let := finiteDimensional_homology (C.branches s u).chains 2
  have h := C.graph_balance s u
  rw [← (HomologicalComplex.homologyMapIso (C.branches s u).dualIso 2).toLinearEquiv.finrank_eq,
    (cohomologyDualEquiv (C.branches s u).chains 2).finrank_eq, Subspace.dual_finrank_eq] at h
  exact h

end Graph

section Compactification

variable {U : SchFT K} (A : Compactification U) (C : BinaryClosedCover A.boundary)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] [Smooth C.left.π] [Smooth C.right.π]

/-- The same count for compactly supported cohomology. This degree needs
only the smoothness of the two strata, not their intersection. -/
theorem compact_two_balance :
    finrank ℚ ((Compactified.supports s A 2).str.W 0) +
      (Nat.card (Paths s C.left) + Nat.card (Paths s C.right)) =
      Nat.card (Paths s C.overlap) + Nat.card (Paths s A.boundary) := by
  have : IsQuasiProjective A.boundary.π :=
    IsQuasiProjective.comp_isImmersion A.inclusion.hom A.ambient.π
  rw [(Compactified.weightEquiv s A 2 0).finrank_eq, ← (C.graphTwo s A.inclusion).finrank_eq]
  exact C.graph_balance s A.inclusion

variable (d : ℕ)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - 2) U).tensor
    (Compactified.supports s A 2).str) (MHS.tate (-(d : ℤ))))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

include hp in
/-- The dual statement in degree 2d−2 of the open scheme. -/
theorem top_two_balance :
    finrank ℚ (Filtered.Graded (singularMHS s (2 * (d : ℤ) - 2) U).W (2 * (d : ℤ))) +
      (Nat.card (Paths s C.left) + Nat.card (Paths s C.right)) =
      Nat.card (Paths s C.overlap) + Nat.card (Paths s A.boundary) := by
  rw [(MHS.topWeightEquiv p hp (Compactified.nonnegative s A 2 (-1) (by decide))).finrank_eq,
    Subspace.dual_finrank_eq]
  exact C.compact_two_balance s A

include hp in
/-- For connected pieces meeting in r components of the overlap, the circuit
rank is r−1 whenever the whole boundary is connected. -/
theorem top_two_connected (hl : Nat.card (Paths s C.left) = 1)
    (hr : Nat.card (Paths s C.right) = 1) (hz : Nat.card (Paths s A.boundary) = 1) :
    finrank ℚ (Filtered.Graded (singularMHS s (2 * (d : ℤ) - 2) U).W (2 * (d : ℤ))) =
      Nat.card (Paths s C.overlap) - 1 := by
  have h := C.top_two_balance s A d p hp
  rw [hl, hr, hz] at h
  omega

end Compactification

end StackMHS.Boundary.BinaryClosedCover
