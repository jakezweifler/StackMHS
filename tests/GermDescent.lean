module

import StackMHS.Duality.GermNerve
import StackMHS.Duality.GermCone
import StackMHS.Geometry.ProperOrbitLocal

open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent StackMHS.Descent.Groupoid StackMHS.Betti.GermSum
open OAI.NumberTheory.Transcendence
open scoped Simplicial

noncomputable section

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] [UniversallyClosed (endpoints G).hom] [CompactSpace (Orbit G b)]

-- No properness on either individual face, nor compactness of X's orbit space.
example {X : SimplicialObject (SchFT ℂ)} {f : X ⟶ nerve G} (hf : IsCartesian f) (a : ℤ) :
    (invariant b X).H a ≃ₗ[ℚ] SimplicialBetti.HB b ℚ X a :=
  have := locallyCompactSpace_pt (objects G) b
  restrictionEquiv G b hf a

#check SimplicialCell.bijective_fromInvariant
#print axioms SimplicialCell.bijective_fromInvariant
#print axioms SimplicialCell.positiveRows_of_contraction
#print axioms compareAt
#print axioms properSupport_joint
#print axioms push_pos
#print axioms exists_positive_weight
#print axioms along_proper
#print axioms sumAlong_invariant
#print axioms average_pull
#print axioms average_square
#print axioms StackMHS.Betti.GermSum.normalize
#print axioms positiveRows
#print axioms StackMHS.Betti.GermSum.nerveEquiv
#print axioms Normalized.restrict
#print axioms nerve_joint
#print axioms nerve_faces
#check nerve_normalized
#print axioms nerve_normalized
#check restrictionEquiv
#print axioms restrictionEquiv
#print axioms pairEquiv
