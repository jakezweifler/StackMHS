import StackMHS.Descent.QuotientComparison

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack Stacks.Groupoids
open StackMHS StackMHS.Descent
open scoped StackMHS.Descent.StackPresentation

#check @StackQuotient.smooth
#check @StackQuotient.stack
#check @StackQuotient.model
#check @StackQuotient.map
#check @StackQuotient.presentationIso
#check @StackQuotient.modelIso
#check @StackQuotient.square
#check @StackQuotient.modelMap_naturality

#print axioms StackQuotient.smooth
#print axioms StackQuotient.stack
#print axioms StackQuotient.presentation
#print axioms StackQuotient.schemes
#print axioms StackQuotient.model
#print axioms StackQuotient.map
#print axioms StackQuotient.source_eq
#print axioms StackQuotient.target_eq
#print axioms StackQuotient.compose_site
#print axioms StackQuotient.compose_eq
#print axioms StackQuotient.identity_eq
#print axioms StackQuotient.toModel
#print axioms StackQuotient.fromModel
#print axioms StackQuotient.presentationIso
#print axioms StackQuotient.modelIso
#print axioms StackQuotient.pointwise_naturality
#print axioms StackQuotient.fiber_eq
#print axioms StackQuotient.point_eq
#print axioms StackQuotient.point_naturality
#print axioms StackQuotient.comparison
#print axioms StackQuotient.comparison_over
#print axioms StackQuotient.atPoint
#print axioms StackQuotient.atPoint_over
#print axioms StackQuotient.atPoint_naturality
#print axioms StackQuotient.square
#print axioms StackQuotient.modelMap_naturality

open StackMHS.Descent.StackQuotient

universe w

/-- The identity of a presenting groupoid acts identically on the
localized model of its actual fppf quotient. -/
example {B : BigFppfSite.{0}} {S : Scheme.{0}} [IsAffine S] (hS : B.Contains S)
    {G : GroupoidScheme S} (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    [Smooth G.source.left] [IsSFT G.objects.hom] [IsSFT G.arrows.hom] :
    AtlasSpace.modelMap (model.{w} hS hU hR).presentation (model.{w} hS hU hR).schemes
      (model.{w} hS hU hR).presentation (model.{w} hS hU hR).schemes
      (StackQuotient.map.{w} hS hU hR hU hR (AlgebraicGeometry.GroupoidScheme.Hom.id G))
      (StackQuotient.stack.{w} hS hU hR).property = 𝟙 _ := by
  apply (cancel_epi (modelIso.{w} hS hU hR).hom).mp
  refine (modelMap_naturality.{w} hS hU hR hU hR
    (AlgebraicGeometry.GroupoidScheme.Hom.id G)).trans ?_
  change (Presentation.project S).map (𝟙 (Presentation.of G)) ≫
    (modelIso.{w} hS hU hR).hom = _
  exact (congrArg (· ≫ (modelIso.{w} hS hU hR).hom)
    ((Presentation.project S).map_id (Presentation.of G))).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)
