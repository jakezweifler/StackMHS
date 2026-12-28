module

import StackMHS.Boundary.AtlasInteriorStack

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary
open StackMHS.Boundary.NCAtlas
open scoped Simplicial StackMHS.Descent.Groupoid

#check ambient_contains_objects
#check ambient_contains_arrows
#check interiorStack
#check interiorCohomology
#check interiorLevelwiseIso_natural
#check interiorStack_vanish

#print axioms StackMHS.Boundary.NCAtlas.ambient_contains_objects
#print axioms StackMHS.Boundary.NCAtlas.ambient_contains_arrows
#print axioms StackMHS.Boundary.NCAtlas.interiorStackMap
#print axioms StackMHS.Boundary.NCAtlas.interiorCohomology_natural
#print axioms StackMHS.Boundary.NCAtlas.interiorLevelwiseIso
#print axioms StackMHS.Boundary.NCAtlas.interiorLevelwiseIso_natural
#print axioms StackMHS.Boundary.NCAtlas.interiorNerve_vanish
#print axioms StackMHS.Boundary.NCAtlas.interiorStack_vanish

universe w
variable {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ)) (A : NCAtlas (Sp ℂ))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

example : B.Contains A.interior.groupoid.arrows.left := A.interior_contains_arrows hS

noncomputable example (i : ℤ) : SFTStack.H (RingHom.id ℂ) i (A.interiorStack.{w} hS) ≅
    MHSCat.of (Betti.simplicialMHS (RingHom.id ℂ) i A.levelwiseInterior) :=
  A.interiorLevelwiseIso _ i hS

example [Smooth A.groupoid.objects.hom] :
    (SFTStack.H (RingHom.id ℂ) 1 (A.interiorStack.{w} hS)).str.W 0 = ⊥ :=
  A.interiorStack_vanish _ hS 1 (by decide)
