module

import StackMHS.Hodge.QuotientNatural
import StackMHS.Hodge.StackPull

open AlgebraicGeometry CategoryTheory StackMHS StackMHS.SFTStack
open StackMHS.Betti StackMHS.FiniteAction

#check @SFTStack.compute_natural
#check @SFTStack.pull_formula
#check @SFTStack.retract_natural
#check @SFTStack.quotientIso_natural
#check @SFTStack.quotientCohomology_natural
#check @stackGroupoid_natural
#check @stackInvariants_natural
#check @stackInvariants_apply
#check @stackForget_naturality
#check @stackInteriorPull_restriction

#print axioms SFTStack.compute_natural
#print axioms SFTStack.restrict_natural
#print axioms SFTStack.pull_formula
#print axioms SFTStack.pull_eq_iff
#print axioms SFTStack.retract_natural
#print axioms SFTStack.quotientIso_natural
#print axioms SFTStack.quotientCohomology_natural
#print axioms stackGroupoid_natural
#print axioms stackInvariants_natural
#print axioms stackInvariants_apply
#print axioms stackRestriction_natural
#print axioms stackForget_naturality
#print axioms stackInteriorPull
#print axioms stackInteriorPull_restriction

universe w

variable {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    {G J : Type} [Group G] [Finite G] [Group J] [Finite J]
    {X : SchFT ℂ} (hX : B.Contains X.X) (a : G →* End X)
    (b : J →* End X) (φ : G →* J)

/-- Restriction along a change of group does not change the class
on the common atlas. Neither action has to be free. -/
example (e : ∀ g, (a g).asHom ≫ 𝟙 X = 𝟙 X ≫ (b (φ g)).asHom) (i : ℤ) :
    (ordinary (RingHom.id ℂ) i).map (stackMap.{w} hS hX hX a b φ (𝟙 X) e).op ≫
      stackRestriction.{w} (RingHom.id ℂ) i hS hX a =
        stackRestriction.{w} (RingHom.id ℂ) i hS hX b := by
  rw [stackRestriction_natural, singularPull_id]
  exact Category.comp_id _
