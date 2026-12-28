module

import StackMHS.Boundary.AtlasSign

open AlgebraicGeometry CategoryTheory StackMHS StackMHS.Boundary
open NCAtlas

#check @SimplicialClopen.cohomologyEquiv
#check @signRestrictionIso
#check @signHomologyIso
#print axioms SimplicialClopen.total_glue
#print axioms SimplicialClopen.cohomologyEquiv
#print axioms pieceEquiv
#print axioms repeated_zero
#print axioms alternating_detected
#print axioms distinct_surjective
#print axioms restrict_bijective
#print axioms signRestrictionIso
#print axioms signHomologyIso

-- The termwise isomorphism is induced by the actual open inclusions.
example {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (s : K →+* ℂ) (q : ℤ) (n : ℕ) :
    IsIso ((A.restrictRow s q).cochainsMap.f n) := A.restrict_isIso s q n
