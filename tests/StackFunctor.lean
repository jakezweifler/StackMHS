module

import StackMHS.Hodge.StackFunctor

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.SFTStack

#check @SchemeModel.ofAtlas
#check @SFTStack.mk
#check @SFTStack.ordinary
#check @SFTStack.pull
#check @SFTStack.pull_comp
#check @SFTStack.inModelIso
#check @SFTStack.inModelIso_natural
#check @SFTStack.weight_bounds

#print axioms SchemeModel.ofAtlas
#print axioms SFTStack.ofMap_eq_iff
#print axioms SFTStack.represented
#print axioms SFTStack.represented_comp
#print axioms SFTStack.represented_identity
#print axioms SFTStack.resolve
#print axioms SFTStack.change
#print axioms SFTStack.change_trans
#print axioms SFTStack.toPresentation
#print axioms SFTStack.ordinary
#print axioms SFTStack.pull_id
#print axioms SFTStack.pull_comp
#print axioms SFTStack.pull_eq_of_iso
#print axioms SFTStack.inModelIso_trans
#print axioms SFTStack.inModelIso_natural
#print axioms SFTStack.weight_bounds

universe w

variable {B : BigFppfSite.{0}} {hS : B.Contains (Sp ℂ)}
    {X Y : SFTStack.{w} B (Sp ℂ) hS}

/-- A splitting up to a 2-isomorphism induces a splitting on cohomology. -/
example (f : X.stack ⟶ Y.stack) (g : Y.stack ⟶ X.stack) (u : f ≫ g ≅ 𝟙 X.stack) (i : ℤ) :
    SFTStack.pull (X := Y) (Y := X) (RingHom.id ℂ) i g ≫
      SFTStack.pull (X := X) (Y := Y) (RingHom.id ℂ) i f =
        𝟙 (SFTStack.H (RingHom.id ℂ) i X) := by
  rw [← pull_comp, pull_eq_of_iso _ _ u, pull_id]
