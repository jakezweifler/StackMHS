module

import StackMHS.Boundary.AtlasStrataFirst

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS StackMHS.Boundary

noncomputable section

universe w
variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
  {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))

example (p q : ℕ) :
    (A.distinctStackRow.{w} (RingHom.id ℂ) q hS).obj p =
      SFTStack.H (RingHom.id ℂ) q (A.distinctStack.{w} hS p) := rfl

example (ι : Fin 1 ↪ Fin 2) (q : ℕ) :
    (A.distinctStackRow.{w} (RingHom.id ℂ) q hS).map ι =
      MHSCat.hom ((SFTStack.ordinary (RingHom.id ℂ) q).map
        (A.distinctStackMap.{w} hS ι).op) := rfl

example :
    ((A.signedSequence (RingHom.id ℂ) 3).page 1).X (2,2) ≅
      (A.distinctStackRow.{w} (RingHom.id ℂ) 2 hS).term 2 :=
  A.stackSignedFirst.{w} _ hS 3 2 2 (by decide)

#check NCAtlas.distinctStackRow
#check NCAtlas.stackSignedFirst
#check NCAtlas.stackSignedFirst_d
#check NCAtlas.stackSignedSecond
#check NCAtlas.signedPresentationAbutment
#print axioms NCAtlas.distinctStackRow
#print axioms NCAtlas.stackToDistinct
#print axioms NCAtlas.distinctToStack
#print axioms NCAtlas.stackSignedTerm
#print axioms NCAtlas.stackSignedRowIso
#print axioms NCAtlas.stackSignedFirst
#print axioms NCAtlas.stackSignedFirst_d
#print axioms NCAtlas.stackSignedSecond
#print axioms NCAtlas.signedPresentationAbutment
