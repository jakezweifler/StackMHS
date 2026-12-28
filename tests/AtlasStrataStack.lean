module

import StackMHS.Boundary.AtlasStrataStack

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS StackMHS.Boundary

noncomputable section

universe w
variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
  {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))

include A in
example (n : ℕ) : SFTStack.{w} B (Sp ℂ) hS := A.distinctStack hS n

example (ι : Fin 2 ↪ Fin 3) :
    A.distinctStack.{w} hS 3 ⟶ A.distinctStack.{w} hS 2 :=
  A.distinctStackMap hS ι

example [Smooth A.groupoid.objects.hom] (n : ℕ) (q : ℤ) (hq : 0 < q) :
    (SFTStack.H (RingHom.id ℂ) q (A.distinctStack.{w} hS n)).str.W 0 = ⊥ :=
  A.distinctStack_vanish (RingHom.id ℂ) q hS n hq

#check NCAtlas.distinctStack
#check NCAtlas.distinctStackCohomology
#check NCAtlas.distinctStackCohomology_natural
#check NCAtlas.distinctStack_vanish
#print axioms NCAtlas.distinctStack
#print axioms NCAtlas.distinctStackMap_refl
#print axioms NCAtlas.distinctStackMap_trans
#print axioms NCAtlas.distinctStackProjection
#print axioms NCAtlas.distinctQuotientCohomology_natural
#print axioms NCAtlas.distinctStackCohomology
#print axioms NCAtlas.distinctStackCohomology_natural
#print axioms NCAtlas.distinctStack_vanish
