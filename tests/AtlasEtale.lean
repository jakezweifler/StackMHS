module

import StackMHS.Duality.AtlasEtale

open CategoryTheory AlgebraicGeometry
open StackMHS StackMHS.Boundary StackMHS.Boundary.NCAtlas StackMHS.Descent.Groupoid
open StackMHS.Betti.FiniteTransfer OAI.NumberTheory.Transcendence.Betti

#check inverseIso
#check interior_target_square
#check arrows_truePair
#check chartPD
#check overlapPD
#check dualPair_swap

#print axioms StackMHS.Descent.Groupoid.inverseIso
#print axioms StackMHS.Boundary.NCAtlas.interior_target_square
#print axioms StackMHS.Boundary.NCAtlas.interior_source_proper
#print axioms StackMHS.Boundary.NCAtlas.interior_target_proper
#print axioms StackMHS.Boundary.NCAtlas.arrows_truePair
#print axioms StackMHS.Boundary.NCAtlas.overlapInverse_involutive
#print axioms StackMHS.Boundary.NCAtlas.chartPD
#print axioms StackMHS.Boundary.NCAtlas.overlapPD
#print axioms StackMHS.Boundary.NCAtlas.inverse_pullPair_source
#print axioms StackMHS.Boundary.NCAtlas.inverse_pull_target
#print axioms StackMHS.Boundary.NCAtlas.dualPair_swap

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper A.groupoid.objects.hom]
    [IsProper (source A.groupoid).hom]
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)

example : IsProper (source A.interior.groupoid).hom := inferInstance
example : IsProper (target A.interior.groupoid).hom := inferInstance
example : Etale (source A.interior.groupoid).hom := inferInstance
example : Etale (target A.interior.groupoid).hom := inferInstance

local notation "s" => Sp.pt (RingHom.id ℂ)

include hd

example : SFT.PDPair A.overlapInclusion A.overlapOpen d := A.overlapPD hd

-- In degree zero against top relative cohomology the two formulas agree.
example (x : cohom ℚ ((objects A.interior.groupoid).pt s) 0)
    (y : relCohom ℚ (A.chartInclusion.an s) (2*d)) :
    dualPair (A.overlapInclusion.an s) (A.overlapOpen.an s) d (zero_add _)
      (pullH ℚ ((source A.interior.groupoid).an s) 0 x)
      (pullPairH s A.chartTarget_square.w _ y) =
    dualPair (A.overlapInclusion.an s) (A.overlapOpen.an s) d (zero_add _)
      (pullH ℚ ((target A.interior.groupoid).an s) 0 x)
      (pullPairH s A.chartSource_square.w _ y) :=
  A.dualPair_swap s (zero_add _) hd x y
