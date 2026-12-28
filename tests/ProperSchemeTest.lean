module

import StackMHS.Geometry.ProperSchemeTest

open AlgebraicGeometry Stacks.Groupoids
open StackMHS StackMHS.Descent.Groupoid

-- The original chart is not required to be affine, quasi-projective or proper.
example (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] [IsProper (endpoints G).hom]
    [Smooth (objects G).π] [CompactSpace (Orbit G (Sp.pt (RingHom.id ℂ)))]
    {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d) : HasSchemeTest G d :=
  hasSchemeTest G hd

#check @exists_affine_refinement
#check @hasSchemeTest
#print axioms etale_source_of_refinement
#print axioms affine_arrows
#print axioms exists_affine_etale_scheme
#print axioms exists_affine_refinement
#print axioms HasSchemeTest.push
#print axioms schemeTest_of_affine
#print axioms hasSchemeTest
