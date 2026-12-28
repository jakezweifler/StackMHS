module

import StackMHS.Boundary.AtlasInteriorRelative

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary
open StackMHS.Boundary.NCAtlas
open scoped Simplicial StackMHS.Descent.Groupoid

#check restriction_source_square
#check restriction_etale
#check divisorStack
#check divisorCohomology_natural
#check stackRelativeLongExact
#check stackForget_levelwise
#check stackForget_injection

#print axioms StackMHS.Boundary.NCAtlas.restricted_cartesian
#print axioms StackMHS.Boundary.NCAtlas.restriction_source_square
#print axioms StackMHS.Boundary.NCAtlas.restriction_etale
#print axioms StackMHS.Boundary.NCAtlas.divisorStackMap
#print axioms StackMHS.Boundary.NCAtlas.divisorCohomology_natural
#print axioms StackMHS.Boundary.NCAtlas.stackToAmbient_nerve
#print axioms StackMHS.Boundary.NCAtlas.stackRelativeLongExact
#print axioms StackMHS.Boundary.NCAtlas.stackForget_nerve
#print axioms StackMHS.Boundary.NCAtlas.stackForget_levelwise
#print axioms StackMHS.Boundary.NCAtlas.stackForget_injection

universe w
variable {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ)) (A : NCAtlas (Sp ℂ))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

example : Etale A.restriction.groupoid.source.left := inferInstance
example : B.Contains A.restriction.groupoid.arrows.left := A.restriction_contains_arrows hS

example (i : ℤ) :
    Function.Exact (MHSCat.hom (A.stackToAmbient.{w} i hS)).toLinearMap
      (MHSCat.hom ((SFTStack.ordinary (RingHom.id ℂ) i).map
        (A.divisorStackMap.{w} hS).op)).toLinearMap :=
  (A.stackRelativeLongExact.{w} hS).mid i

example [Smooth A.groupoid.objects.hom]
    (x : reducedCohomology A.boundary.chains 0 (by decide)) :
    MHSCat.hom (A.stackForget.{w} 1 hS) (A.stackInjection 0 (by decide) x) = 0 :=
  A.stackForget_injection hS 0 (by decide) x
