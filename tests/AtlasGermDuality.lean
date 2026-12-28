module

import StackMHS.Boundary.AtlasGermDuality

open AlgebraicGeometry StackMHS.Descent.Groupoid StackMHS.Boundary
open StackMHS.Betti.GermSum

noncomputable section

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper (endpoints A.groupoid).hom]
    [CompactSpace (Orbit A.groupoid (Sp.pt (RingHom.id ℂ)))]
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)

example (m : ℤ) :
    A.ordinary (2*d-m) ≃ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  A.germPoincare hd (sub_add_cancel (2*(d : ℤ)) m)

#check @NCAtlas.germCup
#check @NCAtlas.germPairing_perfect
#check @NCAtlas.germBoundary_surjective
#print axioms openRestriction_injective
#print axioms openRestriction_surjective
#print axioms openEquiv
#print axioms toRelativeRows_bijective
#print axioms supportedEquiv
#print axioms NCAtlas.germOrdinaryEquiv
#print axioms NCAtlas.germSupportedEquiv
#print axioms NCAtlas.germCup_apply
#print axioms NCAtlas.germIntegral
#print axioms NCAtlas.germPairing_apply
#print axioms NCAtlas.germPairing_bijective
#print axioms NCAtlas.germPairing_perfect
#print axioms NCAtlas.germPoincare
#print axioms NCAtlas.germBoundary_eval
#print axioms NCAtlas.germBoundary_surjective
