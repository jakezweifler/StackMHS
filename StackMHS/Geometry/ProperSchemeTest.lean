module

public import StackMHS.Geometry.OrbitTest
public import StackMHS.Geometry.RefinedTest

/-!
# Proper scheme tests for arbitrary smooth presentations

Apply the projective tuple construction to an affine refinement. Its
Čech morphism composes with the refinement map. Only the target of
the presentation is changed in this step.
-/

public section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids

namespace StackMHS.Descent.Groupoid

theorem hasSchemeTest (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom]
    [IsSFT G.arrows.hom] [Etale (source G).hom] [IsProper (endpoints G).hom]
    [Smooth (objects G).π] [CompactSpace (Orbit G (Sp.pt (RingHom.id ℂ)))]
    {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d) : HasSchemeTest G d := by
  apply schemeTest_of_affine G hd
  intro H _ _ _ _ _ _ _ _ h
  have : IsQuasiProjective (objects H).π := IsQuasiProjective.of_affine _
  have : IsQuasiProjective (arrows H).π := IsQuasiProjective.of_affine _
  obtain ⟨Y,V,p,T,a,hproj,hsm,hdim,he,hs,hT,hq,hD⟩ := exists_orbitTest H h
  exact ⟨Y,V,p,p.hom ⁻¹ᵁ T,a,IsProjective.isProper Y.π,hsm,hdim,he,hs,
    hT.preimage p.hom.isOpenMap,hq,hD⟩

end StackMHS.Descent.Groupoid
