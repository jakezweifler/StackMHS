module

import StackMHS.Boundary.AtlasStrataZero

open AlgebraicGeometry CategoryTheory
open StackMHS StackMHS.Boundary

noncomputable section

universe w
variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
  {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))

example : A.distinctStack.{w} hS 0 ≅ A.ambientStack.{w} hS := A.distinctStackZeroIso hS

example (ι : Fin 0 ↪ Fin 1) : A.distinctStackMap.{w} hS ι ≫ (A.distinctStackZeroIso hS).hom =
    A.distinctStackProjection hS 1 :=
  A.distinctStack_augmentation hS ι

example :
    A.distinctPresentation 0 ≅ Presentation.of A.groupoid := A.distinctPresentationZeroIso

#check NCAtlas.distinctPresentationZeroIso
#check NCAtlas.distinctStackZeroIso
#check NCAtlas.distinctStack_augmentation
#check NCAtlas.distinctStackCohomology_projection
#print axioms NCAtlas.emptyObjects
#print axioms NCAtlas.emptyArrows
#print axioms NCAtlas.distinctPresentationZeroIso
#print axioms NCAtlas.distinctReindex_projection
#print axioms NCAtlas.distinctStackZeroIso
#print axioms NCAtlas.distinctStackMap_projection
#print axioms NCAtlas.distinctStack_augmentation
#print axioms NCAtlas.distinctStackCohomology_projection
