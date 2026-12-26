import StackMHS.Weights.SupportedProper

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

-- This test places no smoothness or reducedness assumption on X or D.
example {D X : SchFT K} [IsProjective X.π] (z : D ⟶ X) [IsClosedImmersion z.hom] :
    (schemePair s i z).W i = ⊤ := by
  have : IsProjective D.π := by
    rw [← z.over]
    exact IsProjective.comp_isClosedImmersion _ _
  exact schemePair_projective_upper s i z

example (U : SchFT K) [IsQuasiProjective U.π] (A : Compactification U) :
    (A.supported s i).str.W i = ⊤ := supported_upper s i U A

example (U : SchFT K) [IsQuasiProjective U.π] [Smooth U.π] :
    (MHSCat.hom (schemeForgetSupport s i U)).image.IsPure i := interior_pure s i U

example (S : SchFT K) [IsProper S.π] : (schemeMHS s i S).W i = ⊤ :=
  scheme_proper_upper s i S

#check @Geometry.induction_closed
#check @Geometry.exists_projective_resolution
#check @Geometry.induction_projective
#check @scheme_upper_of_proper_excision
#check @scheme_projective_upper
#check @schemePair_projective_upper
#check @schemeCompactSupport_weights
#check @interior_pure
#check @scheme_proper_upper
#check @schemePair_proper_upper
#check @compactSupport_weights
#print axioms Geometry.induction_closed
#print axioms Geometry.exists_smooth_immersion
#print axioms Geometry.exists_projective_resolution
#print axioms Geometry.induction_projective
#print axioms MHS.Hom.weight_top_of_exact
#print axioms MHSCat.weight_top_of_iso
#print axioms schemePair_upper_of_bounds
#print axioms scheme_upper_of_proper_excision
#print axioms scheme_projective_upper
#print axioms schemePair_projective_upper
#print axioms MHS.Hom.image_pure_of_bounds
#print axioms compactSupport_nonnegative
#print axioms supported_upper_of_projective
#print axioms supported_upper
#print axioms compactSupport_upper
#print axioms schemeCompactSupport_weights
#print axioms schemeForgetSupport
#print axioms interior_pure
#print axioms Geometry.exists_affine_open
#print axioms scheme_proper_upper
#print axioms schemePair_proper_upper
#print axioms compactSupport_weights
