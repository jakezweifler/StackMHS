module

import examples.Gm
import examples.NodalCurve

/-! Public interfaces of the worked examples. Run after `lake build examples`. -/

open AlgebraicGeometry CategoryTheory Module
open StackMHS StackMHS.Examples

#check @MultiplicativeGroup.topWeight
#check @MultiplicativeGroup.cohomology
#check @PuncturedCurve.weights
#check @PuncturedCurve.weightOneIso
#check @PuncturedCurve.boundaryIso
#check @NodalCurve.genus_two
#check @NodalCurve.loopIso
#check @NodalCurve.vertexIso
#check @NodalCurve.punctureIso

-- The public generator is an isomorphism on singular cohomology itself.
noncomputable example : HsingQ (TopCat.of (points (Gm ℂ))) 1 ≃ₗ[ℚ] ℚ :=
  (MHSCat.forget.mapIso MultiplicativeGroup.cohomology).toLinearEquiv

-- A connected smooth curve with just one puncture gains no top-weight class.
example {D U X : SchFT ℂ} {b : D ⟶ X} {j : U ⟶ X}
    [Smooth X.π] [IsProjective X.π] [PathConnectedSpace (points X)]
    [Finite (points D)] (pair : SFT.TruePair b j) (dimX : ∀ x, X.π.rdim x = 1)
    (one : Nat.card (points D) = 1) : multiplicity U 2 = 0 := by
  rw [PuncturedCurve.weight_two pair dimX, one]

-- Exercise the original public names, including the results now exported from the library.
#print axioms points
#print axioms H1
#print axioms StackMHS.Examples.multiplicity
#print axioms graded_rank
#print axioms weight_rank_iso
#print axioms classical_rank
#print axioms classical_total
#print axioms classical_negative
#print axioms component_card
#print axioms discrete_h1
#print axioms finite_pair_rank
#print axioms topTateIso
#print axioms MultiplicativeGroup.line
#print axioms MultiplicativeGroup.inclusion
#print axioms MultiplicativeGroup.ideal
#print axioms MultiplicativeGroup.boundary
#print axioms MultiplicativeGroup.divisor
#print axioms MultiplicativeGroup.pair
#print axioms MultiplicativeGroup.overlap
#print axioms MultiplicativeGroup.pole
#print axioms MultiplicativeGroup.pole_injective
#print axioms MultiplicativeGroup.boundary_points
#print axioms MultiplicativeGroup.twoPoints
#print axioms MultiplicativeGroup.boundaryComparison
#print axioms MultiplicativeGroup.top_dimension
#print axioms MultiplicativeGroup.reduced_dimension
#print axioms MultiplicativeGroup.loop
#print axioms MultiplicativeGroup.weight_one_bot
#print axioms MultiplicativeGroup.weight_two_top
#print axioms MultiplicativeGroup.projectionIso
#print axioms MultiplicativeGroup.topWeight
#print axioms MultiplicativeGroup.cohomology
#print axioms MultiplicativeGroup.cohomology_apply
#print axioms MultiplicativeGroup.projective_line
#print axioms NodalCurve.pointScheme
#print axioms NodalCurve.forgetNode
#print axioms NodalCurve.normalizationIso
#print axioms NodalCurve.pull_surjective
#print axioms NodalCurve.step
#print axioms NodalCurve.positive_rank
#print axioms NodalCurve.positiveIso
#print axioms NodalCurve.loop_kernel
#print axioms NodalCurve.indicator_exists
#print axioms NodalCurve.indicator
#print axioms NodalCurve.indicator_value
#print axioms NodalCurve.branchClass
#print axioms NodalCurve.reverse
#print axioms NodalCurve.branch_ne_zero
#print axioms NodalCurve.indicatorMap
#print axioms NodalCurve.loopIso
#print axioms NodalCurve.vertexIso
#print axioms NodalCurve.punctureIso
#print axioms NodalCurve.genus_two
#print axioms PuncturedCurve.curvePair
#print axioms PuncturedCurve.pairing
#print axioms PuncturedCurve.perfect
#print axioms PuncturedCurve.boundaryCohomology
#print axioms PuncturedCurve.gradedComparison
#print axioms PuncturedCurve.boundaryEquiv
#print axioms PuncturedCurve.boundaryIso
#print axioms PuncturedCurve.weight_zero
#print axioms PuncturedCurve.relativeOneIso
#print axioms PuncturedCurve.dualTwist
#print axioms PuncturedCurve.weightOneIso
#print axioms PuncturedCurve.weight_one
#print axioms PuncturedCurve.weight_two
#print axioms PuncturedCurve.weights

#print axioms MHS.projectionIso
#print axioms MHS.dualTwist
#print axioms Betti.First.multiplicity_zero
#print axioms Betti.First.finrank_eq_sum
#print axioms Betti.First.weight_two_top
#print axioms Betti.relativePoincareMHS_perfect
#print axioms Boundary.PointExcision.relativeIso
#print axioms Boundary.PointExcision.pull_surjective
#print axioms Boundary.PointExcision.step
#print axioms Boundary.PointExcision.positive_rank
#print axioms Boundary.PointExcision.positiveIso
#print axioms Boundary.PointExcision.kernel
