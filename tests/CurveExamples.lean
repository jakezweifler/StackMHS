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

#print axioms finite_pair_rank
#print axioms topTateIso
#print axioms MultiplicativeGroup.boundary_points
#print axioms MultiplicativeGroup.twoPoints
#print axioms MultiplicativeGroup.boundaryComparison
#print axioms MultiplicativeGroup.reduced_dimension
#print axioms MultiplicativeGroup.top_dimension
#print axioms MultiplicativeGroup.topWeight
#print axioms MultiplicativeGroup.cohomology
#print axioms MultiplicativeGroup.cohomology_apply
#print axioms MultiplicativeGroup.projective_line
#print axioms PuncturedCurve.perfect
#print axioms PuncturedCurve.boundaryIso
#print axioms PuncturedCurve.weightOneIso
#print axioms PuncturedCurve.weights
#print axioms NodalCurve.normalizationIso
#print axioms NodalCurve.pull_surjective
#print axioms NodalCurve.positiveIso
#print axioms NodalCurve.loop_kernel
#print axioms NodalCurve.branch_ne_zero
#print axioms NodalCurve.reverse
#print axioms NodalCurve.loopIso
#print axioms NodalCurve.vertexIso
#print axioms NodalCurve.punctureIso
#print axioms NodalCurve.genus_two
