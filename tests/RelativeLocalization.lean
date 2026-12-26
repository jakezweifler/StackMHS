module

import StackMHS.Boundary.RelativeLocalization

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti StackMHS.ActionNerve

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
  {U Z X : SchFT K} [Nonempty (Compactification U)] [Nonempty (Compactification Z)]
  [Nonempty (Compactification X)]
  (a : G →* End U) (b : G →* End Z) (c : G →* End X)
  (u : U ⟶ X) [IsOpenImmersion u.hom] (z : Z ⟶ X) [IsClosedImmersion z.hom]
  (h : Set.range z.hom = (Set.range u.hom)ᶜ)
  (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom)
  (ez : ∀ g, (b g).asHom ≫ z = z ≫ (c g).asHom)

include h in
/-- Exactness survives taking weight zero on compact supports. -/
theorem quotient_weight_zero (i : ℤ) :
    Function.Exact ((MHSCat.hom (supportOpen s i a c u eu)).weightMap 0)
      ((MHSCat.hom (supportPull s i b c (MonoidHom.id G) z ez)).weightMap 0) :=
  ((supportLocalization s a b c u z h eu ez).weight 0).mid i

#print axioms MHS.Hom.fixed_exact
#print axioms MHS.Hom.fixed_bijective
#print axioms openPush_action
#print axioms closedPull_action
#print axioms localizationDelta_action
#print axioms invariantLocalization
#print axioms invariantForget_proper
#print axioms supportLocalization
#print axioms supportDelta_invariants
#print axioms forgetCompact_naturality
#print axioms forgetCompact_proper
#print axioms properIso
#print axioms quotient_weight_zero
