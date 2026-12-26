module

public import StackMHS.Hodge.StackPresentation
public import StackMHS.Descent.StackEquivalence

/-!
# Equivalences induced on fppf quotient stacks

Let f be a homomorphism of SFT groupoid schemes whose realization induces
an equivalence of the Stacks quotient stacks over a big fppf site. If the
source groupoid has smooth source, the morphism becomes invertible in the
localization of presentations. Consequently the geometric pullback is
invertible as a rational mixed Hodge morphism.

This treats equivalences induced by homomorphisms of presentations.
General morphisms of stacks may require a change of presentation first.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.StackEquivalence

namespace StackMHS

section General

variable {S : Scheme.{0}} {P Q : Presentation S} (f : P ⟶ Q)
    (B : BigFppfSite.{0}) (hS : B.Contains S)
    (hU : B.Contains P.groupoid.objects.left) (hR : B.Contains P.groupoid.arrows.left)
    (hV : B.Contains Q.groupoid.objects.left) (hA : B.Contains Q.groupoid.arrows.left)
    (he : IsEquivalence (Presentation.hom f) B hS hU hR hV hA)
    [Smooth P.groupoid.source.left]

include he in
theorem Presentation.isIso_project_of_quotient :
    IsIso ((Presentation.project _).map f) := by
  obtain ⟨_, _⟩ := smooth_surjective (hom f) B hS hU hR hV hA he
  exact isIso_project_of_morita f (fullyFaithful (hom f) B hS hU hR hV hA he)

end General

namespace GroupoidBetti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {G H : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    (f : GroupoidScheme.Hom G H)
    (B : BigFppfSite.{0}) (hS : B.Contains (Sp K))
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hV : B.Contains H.objects.left) (hA : B.Contains H.arrows.left)
    (he : IsEquivalence f B hS hU hR hV hA) [Smooth G.source.left]

include he in
theorem isIso_pull_of_quotient : IsIso (pull s i f) :=
  MHSCat.isIso_of_bijective _ (bijective f B hS hU hR hV hA he (Sp.pt s) ℚ i)

/-- The MHS comparison uses the pullback along the specified
homomorphism of scheme groupoids. -/
def quotientIso : cohomology s i H ≅ cohomology s i G :=
  @asIso _ _ _ _ (pull s i f) (isIso_pull_of_quotient s i f B hS hU hR hV hA he)

@[simp] theorem quotientIso_hom : (quotientIso s i f B hS hU hR hV hA he).hom = pull s i f := rfl

end GroupoidBetti

end StackMHS
