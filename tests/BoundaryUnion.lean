module

import StackMHS.Boundary.UnionRanks

/-! The graph model with two orderings of each edge, and its application to supports. -/

open AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti Module
open scoped StackMHS.Betti

#check @AugmentedGraph.atEdge
#check @Cochain.quotient
#check @BinaryClosedCover.graphOne
#check @BinaryClosedCover.graphTwo
#check @BinaryClosedCover.reducedWeightZeroEquiv
#check @BinaryClosedCover.compactWeightZeroEquiv
#check @BinaryClosedCover.comparison_surjective
#check @BinaryClosedCover.comparison_ker
#check @BinaryClosedCover.topWeightEquiv
#check @BinaryClosedCover.compact_two_balance
#check @BinaryClosedCover.top_two_balance
#print axioms AugmentedGraph.pull_trans
#print axioms AugmentedGraph.atEdge
#print axioms AugmentedGraph.coboundary_base
#print axioms AugmentedGraph.coboundary_vertex
#print axioms AugmentedGraph.higher_homology_zero
#print axioms Cochain.initial
#print axioms Cochain.quotient
#print axioms Cochain.quotient_classOf
#print axioms BinaryClosedCover.graphZero
#print axioms BinaryClosedCover.graphOne_vertexClass
#print axioms BinaryClosedCover.graphTwo_edgeClass
#print axioms BinaryClosedCover.reducedWeightZeroEquiv
#print axioms BinaryClosedCover.compactWeightZeroEquiv
#print axioms BinaryClosedCover.compactWeightZeroEquiv_vertex
#print axioms BinaryClosedCover.compactWeightZeroEquiv_edge
#print axioms BinaryClosedCover.comparison_eval
#print axioms BinaryClosedCover.comparison_surjective
#print axioms BinaryClosedCover.comparison_ker
#print axioms BinaryClosedCover.topWeightEquiv
#print axioms BinaryClosedCover.comparison_factorization
#print axioms BinaryClosedCover.circuit_balance
#print axioms BinaryClosedCover.compact_two_balance
#print axioms BinaryClosedCover.top_two_balance
#print axioms BinaryClosedCover.top_two_connected

set_option linter.concreteInstances false

noncomputable section

namespace StackMHS.Boundary.Tests

/-- Two vertices joined by two parallel edges. -/
abbrev parallel : AugmentedGraph where
  Base := Unit
  Vertex := Bool
  Edge := Bool
  aug _ := ()
  src _ := false
  tgt _ := true
  over _ := rfl

/-- The function supported on one edge is a cocycle not arising from
any vertex function. -/
def edgeIndicator : parallel.branches.alternating 2 :=
  parallel.atEdge.symm (fun (x : Bool) => if x then 1 else 0)

theorem not_boundary :
    edgeIndicator ∉ LinearMap.range (parallel.branches.coboundary 1) := by
  rintro ⟨a, ha⟩
  have h : parallel.atEdge edgeIndicator true = parallel.atEdge edgeIndicator false := by
    rw [← ha, parallel.coboundary_vertex, parallel.coboundary_vertex]
  simp [edgeIndicator] at h

/-- The indicator gives a nonzero reduced cohomology class in degree one. -/
example : ∃ x : parallel.branches.cochains.homology 2, x ≠ 0 := by
  have hn : (ComplexShape.up ℕ).next 2 = 3 := (ComplexShape.up ℕ).next_eq' rfl
  obtain ⟨z, hz⟩ := exists_cycle parallel.branches.cochains 2 edgeIndicator (by
    rw [hn]
    exact parallel.higher_zero 0 _)
  refine ⟨parallel.branches.cochains.homologyπ 2 z, ?_⟩
  rw [Ne, homologyπ_eq_zero_iff, hz, (ComplexShape.up ℕ).prev_eq' (show 1+1=2 by rfl),
    parallel.branches.cochains_d]
  exact not_boundary

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) {U : SchFT K}
  [Nonempty (Compactification U)] (A : Compactification U)
  (C : BinaryClosedCover A.boundary) [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π]
  [Smooth C.left.π] [Smooth C.right.π]

/-- Two connected strata intersecting in two components in a connected
boundary give a rank-one weight-zero piece in compact degree two. -/
example (hl : Nat.card (BinaryClosedCover.Paths s C.left) = 1)
    (hr : Nat.card (BinaryClosedCover.Paths s C.right) = 1)
    (hz : Nat.card (BinaryClosedCover.Paths s A.boundary) = 1)
    (ho : Nat.card (BinaryClosedCover.Paths s C.overlap) = 2) :
    finrank ℚ ((compactSupport s 2 U).str.W 0) = 1 := by
  have h := C.compact_two_balance s A
  rw [hl, hr, hz, ho] at h
  exact (show ∀ n : ℕ, n + (1 + 1) = 2 + 1 → n = 1 by omega) _ h

variable [Smooth C.overlap.π]

example : reducedCohomology (C.branches s A.inclusion).chains (-1) (by decide) ≃ₗ[ℚ]
    (compactSupport s 0 U).str.W 0 :=
  C.compactWeightZeroEquiv s A (-1) (by decide)

example : reducedCohomology (C.branches s A.inclusion).chains 1 (by decide) ≃ₗ[ℚ]
    (compactSupport s 2 U).str.W 0 :=
  C.compactWeightZeroEquiv s A 1 (by decide)

example (d : ℕ)
    (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - 1 - 1) U).tensor (compactSupport s 2 U).str)
      (MHS.tate (-(d : ℤ))))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    Function.Surjective (C.comparison s A d 1 (by decide) p) :=
  C.comparison_surjective s A d 1 (by decide) p hp

end StackMHS.Boundary.Tests
