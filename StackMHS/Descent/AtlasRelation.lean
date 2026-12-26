module

public import StackMHS.Descent.AtlasRelationProduct
public import StackMHS.Geometry.StackModel

/-!
# SFT self-intersections of scheme atlases

A smooth map from an SFT scheme to an algebraic stack with affine
diagonal has a self-intersection represented by an SFT scheme.
Affineness over the product of object schemes gives separatedness
and quasi-compactness. Smoothness of the source gives local finite
type. The resulting model uses the original smooth surjective atlas.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.PresheafOfCategories CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Stack
open AlgebraicGeometry.Space (schemeSiteObject siteToOver)

universe w

namespace StackMHS.Descent.AtlasRelation

attribute [local instance] Stack.hasBinaryProducts_bigFppfOver

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}

/-- The site product of two SFT schemes is again SFT. -/
theorem product_sft (U V : BigFppfOver B S hS)
    [IsSFT ((siteToOver B hS).obj U).hom] [IsSFT ((siteToOver B hS).obj V).hom] :
    IsSFT ((siteToOver B hS).obj (U ⨯ V)).hom := by
  have h := (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd U V)).map B.inclusion
  let p := (siteToOver B hS).map (prod.snd : U ⨯ V ⟶ V)
  have : IsSFT p.left :=
    MorphismProperty.of_isPullback (P := @IsSFT) h
      (inferInstanceAs (IsSFT ((siteToOver B hS).obj U).hom))
  rw [← Over.w p]
  infer_instance

variable {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (hX : IsAlgebraicStack.{0,w} B S hS X.val)
    {U : Over S} [IsSFT U.hom] (hU : B.Contains U.left)
    (f : schemeFibredCategory B S hS (schemeSiteObject B hS hU) ⟶ X)
    (hf : Stack.IsRepresentableByAlgebraicSpaces B S hS f.hom)
    (hsm : HasRelativeProperty.{0,0,1,0} B S hS (Space.smoothMorphismProperty B S hS) f hf)

local notation "𝕌" => schemeSiteObject B hS hU

include hX hf hsm in
/-- The source of a smooth scheme atlas remains smooth on the relation. -/
theorem relation_lft {R : Over S} (hR : B.Contains R.left)
    (e : SchemeModel.RepresentsRelation hU hR f) : LocallyOfFiniteType R.hom := by
  let Z := schemeSiteObject B hS hR
  let A : AlgebraicSpaces B S hS := ⟨yoneda.obj 𝕌, isAlgebraicSpace_yoneda B S hS 𝕌⟩
  let D : AlgebraicSpaces B S hS := ⟨yoneda.obj Z, isAlgebraicSpace_yoneda B S hS Z⟩
  let ea := sliceElementsEquivalenceOver 𝕌
  let L := SelfIntersection.selfIntersectionPresentation (U := A) (R := D)
    (𝒰 := schemeFibredCategory B S hS 𝕌) (𝒳 := X) (f := f.hom) ea e hX
  let E : GroupoidInAlgebraicSpaces.SchemePresentation L.groupoid :=
    ⟨U, R, hU, hR, Iso.refl _, Iso.refl _⟩
  have hs := StackPresentation.source_smooth E
    (SelfIntersection.isSmooth_selfIntersectionPresentation_source
      (U := A) (R := D) (F := f) ea e hf hsm hX)
  have : LocallyOfFiniteType E.derealization.objects.hom :=
    inferInstanceAs (LocallyOfFiniteType U.hom)
  change LocallyOfFiniteType E.derealization.arrows.hom
  rw [← Over.w E.derealization.source]
  infer_instance

include hX hf hsm in
/-- An SFT smooth chart and an affine diagonal suffice for the existence
of the SFT scheme of arrows. Surjectivity is not needed at this step. -/
theorem exists_sft (hΔ : Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X)) :
    ∃ (R : Over S) (hR : B.Contains R.left),
      IsSFT R.hom ∧ Nonempty (SchemeModel.RepresentsRelation hU hR f) := by
  obtain ⟨W, p, hp, ⟨e⟩⟩ := exists_product 𝕌 𝕌 f.hom.toFunctor f.hom.toFunctor
    f.hom.w f.hom.w hX hΔ
  let R := (siteToOver B hS).obj W
  have hR : B.Contains R.left := W.left.property
  let q := (siteToOver B hS).map p
  have : AlgebraicGeometry.IsAffineHom q.left := hp
  have : IsSFT ((siteToOver B hS).obj 𝕌).hom := inferInstanceAs (IsSFT U.hom)
  have := product_sft 𝕌 𝕌
  have hq : q.left ≫ ((siteToOver B hS).obj (𝕌 ⨯ 𝕌)).hom = R.hom := Over.w q
  have : IsSeparated R.hom := by rw [← hq]; infer_instance
  have : QuasiCompact R.hom := by rw [← hq]; infer_instance
  have := relation_lft hX hU f hf hsm hR e
  exact ⟨R, hR, {}, ⟨e⟩⟩

include hX hf hsm in
/-- A smooth surjective SFT atlas of a stack with affine diagonal
gives a scheme model, using the self-intersection construction. -/
theorem nonempty_model
    (hsur : HasRelativeProperty.{0,0,1,0} B S hS (Space.surjectiveMorphismProperty B S hS) f hf)
    (hΔ : Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X)) :
    Nonempty (SchemeModel X) := by
  obtain ⟨R, hR, hr, ⟨e⟩⟩ := exists_sft hX hU f hf hsm hΔ
  exact ⟨SchemeModel.ofAtlas hX hU hR f hf hsm hsur e⟩

end StackMHS.Descent.AtlasRelation
