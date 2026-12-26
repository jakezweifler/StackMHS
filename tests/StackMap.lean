import StackMHS.Descent.StackMap

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open AlgebraicGeometry.GroupoidInAlgebraicSpaces
open StackMHS StackMHS.Descent
open scoped StackMHS.Descent.StackPresentation

#check @AtlasPoints.MapLink
#check @AtlasPoints.MapLink.modelMap_spec
#check @AtlasMapSpace.exists_sft_link
#check @AtlasSpace.modelMap
#check @AtlasSpace.modelMap_spec
#check @AtlasSpace.modelMap_eq_of_iso
#check @AtlasSpace.modelMap_eq_inv
#check @AtlasSpace.modelMap_comp

#print axioms AtlasPoints.MapLink.component_fac
#print axioms AtlasPoints.MapLink.component_natural
#print axioms AtlasPoints.MapLink.image_natural
#print axioms AtlasPoints.MapLink.image_comp
#print axioms AtlasPoints.MapLink.image_id
#print axioms AtlasPoints.MapLink.reindex
#print axioms AtlasPoints.MapLink.map_identity
#print axioms AtlasPoints.MapLink.map_comp
#print axioms AtlasPoints.MapLink.hom
#print axioms AtlasPoints.MapLink.square
#print axioms AtlasPoints.MapSquare.precomp
#print axioms AtlasPoints.MapSquare.compare
#print axioms AtlasPoints.MapSquare.trans
#print axioms AtlasPoints.MapSquare.ofIso
#print axioms AtlasPoints.MapSquare.ofSquare
#print axioms AtlasPoints.MapLink.spanSquare
#print axioms AtlasPoints.MapLink.modelMap_span
#print axioms AtlasPoints.MapLink.modelMap_spec
#print axioms AtlasPoints.MapLink.modelMap_eq_of_iso
#print axioms AtlasPoints.MapLink.modelMap_eq
#print axioms AtlasPoints.MapLink.modelMap_comp
#print axioms AtlasPoints.MapLink.modelMap_eq_inv
#print axioms AtlasMapSpace.represented
#print axioms AtlasMapSpace.fst_smooth
#print axioms AtlasMapSpace.fst_surjective
#print axioms AtlasMapSpace.exists_iso
#print axioms AtlasMapSpace.exists_link
#print axioms AtlasMapSpace.exists_sft_link
#print axioms AtlasSpace.exists_modelMap
#print axioms AtlasSpace.modelMap
#print axioms AtlasSpace.modelMap_eq
#print axioms AtlasSpace.modelMap_spec
#print axioms AtlasSpace.modelMap_eq_of_iso
#print axioms AtlasSpace.modelMap_comp
#print axioms AtlasSpace.modelMap_eq_inv
#print axioms AtlasSpace.modelMap_id

universe w z

-- A one-sided inverse up to a stack 2-isomorphism splits strictly on models.
example {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S} [IsAffine S]
    {X Y : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (P : GroupoidPresentation B S hS X.val) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS Y.val) (E : SchemePresentation Q.groupoid)
    [IsSFT D.objects.hom] [IsSFT D.arrows.hom] [IsSFT E.objects.hom] [IsSFT E.arrows.hom]
    (f : X ⟶ Y) (g : Y ⟶ X) (i : f ≫ g ≅ 𝟙 X)
    (hX : IsAlgebraicStack.{0,w} B S hS X.val) (hY : IsAlgebraicStack.{0,z} B S hS Y.val) :
    AtlasSpace.modelMap P D Q E f hY ≫ AtlasSpace.modelMap Q E P D g hX = 𝟙 _ := by
  rw [AtlasSpace.modelMap_comp, AtlasSpace.modelMap_eq_of_iso P D P D hX i,
    AtlasSpace.modelMap_id]
