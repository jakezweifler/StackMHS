/-
The base change argument for the source adapts AxiomMath/Stacks
StacksFrontier/AlgebraicGeometry/Stacks/SelfIntersectionSmoothProjections.lean
(ea58435651f8d008abd1b5ec5e534e75a56957bb, Apache License 2.0).
We work with relative étaleness and the scheme representing the relation.
-/
module

public import StackMHS.Descent.AtlasRelation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeEtaleComposition
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeEtalePresentation
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSquares

/-!
# Étale scheme relations

A stack with affine diagonal and an affine étale chart over an affine
base has an affine scheme of arrows. Its source is the base change of
the chart morphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.PresheafOfCategories CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Stack
open AlgebraicGeometry.Space (schemeSiteObject siteToOver)

universe w

namespace StackMHS.Descent

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}

/-- The chart test for étaleness applied to the representing schemes. -/
theorem StackPresentation.source_etale {Z : AlgebraicSpaces B S hS}
    {G : GroupoidInAlgebraicSpaces B S hS Z}
    (D : GroupoidInAlgebraicSpaces.SchemePresentation G)
    (hs : Space.IsEtale B S hS G.source.hom) : Etale D.derealization.source.left := by
  apply (Space.isEtale_iff_holdsOnEveryEtaleChart B S hS G.arrows.property
    G.objects.property G.source.hom).mp hs _ _ D.arrowsIso.inv D.objectsIso.inv
    (Space.schemeSiteMap B hS D.containsArrows D.containsObjects D.source)
    (Space.presheaf_etale_of_iso B S hS D.arrowsIso.symm)
    (Space.presheaf_etale_of_iso B S hS D.objectsIso.symm)
  rw [D.yoneda_source]
  simp

namespace AtlasRelation

attribute [local instance] Stack.hasBinaryProducts_bigFppfOver

variable {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (hX : IsAlgebraicStack.{0,w} B S hS X.val)
    {U : Over S} [IsSFT U.hom] (hU : B.Contains U.left)
    (f : schemeFibredCategory B S hS (schemeSiteObject B hS hU) ⟶ X)
    (he : IsRelativelyEtale B S hS f)

local notation "𝕌" => schemeSiteObject B hS hU

include hX he in
/-- For an affine chart the scheme of arrows can also be chosen affine. -/
theorem exists_affine_sft [IsAffine S] [IsAffine U.left]
    (hΔ : Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X)) :
    ∃ (R : Over S) (hR : B.Contains R.left),
      IsSFT R.hom ∧ IsAffine R.left ∧ Nonempty (SchemeModel.RepresentsRelation hU hR f) := by
  obtain ⟨W, p, hp, ⟨e⟩⟩ := exists_product 𝕌 𝕌 f.hom.toFunctor f.hom.toFunctor
    f.hom.w f.hom.w hX hΔ
  let R := (siteToOver B hS).obj W
  have hR : B.Contains R.left := W.left.property
  have h := (Over.isPullback_of_binaryFan_isLimit _ (prodIsProd 𝕌 𝕌)).map B.inclusion
  have : IsAffine (B.inclusion.obj (𝕌).left) := inferInstanceAs (IsAffine U.left)
  have : IsAffine (B.inclusion.obj (B.obj hS)) := inferInstanceAs (IsAffine S)
  have : IsAffine ((siteToOver B hS).obj (𝕌 ⨯ 𝕌)).left := IsAffine.of_isPullback h
  let q := (siteToOver B hS).map p
  have : AlgebraicGeometry.IsAffineHom q.left := hp
  have : IsAffine R.left := isAffine_of_isAffineHom q.left
  have := relation_lft hX hU f he.1 (isRelativelySmooth_of_isRelativelyEtale B S hS f he).2 hR e
  exact ⟨R, hR, {}, inferInstance, ⟨e⟩⟩

/-- The specific self-intersection presentation used in the stack MHS
retains étaleness of the atlas on its source map. -/
theorem source_etale {R : Over S} [IsSFT R.hom] (hR : B.Contains R.left)
    (hsur : HasRelativeProperty.{0,0,1,0} B S hS (Space.surjectiveMorphismProperty B S hS) f he.1)
    (e : SchemeModel.RepresentsRelation hU hR f) :
    Etale (SchemeModel.ofAtlas hX hU hR f he.1
      (isRelativelySmooth_of_isRelativelyEtale B S hS f he).2 hsur e).schemes.derealization.source.left := by
  let Z := schemeSiteObject B hS hR
  let A : AlgebraicSpaces B S hS := ⟨yoneda.obj 𝕌, isAlgebraicSpace_yoneda B S hS 𝕌⟩
  let D : AlgebraicSpaces B S hS := ⟨yoneda.obj Z, isAlgebraicSpace_yoneda B S hS Z⟩
  let ea := sliceElementsEquivalenceOver 𝕌
  let L := SelfIntersection.selfIntersectionPresentation (U := A) (R := D)
    (𝒰 := schemeFibredCategory B S hS 𝕌) (𝒳 := X) (f := f.hom) ea e hX
  let E : GroupoidInAlgebraicSpaces.SchemePresentation L.groupoid :=
    ⟨U, R, hU, hR, Iso.refl _, Iso.refl _⟩
  exact StackPresentation.source_etale E
    ((hasRelativeProperty_iff_forall_space_baseChange.{0,0} B S hS
      (Space.etaleMorphisms B S hS) f he.1).mp he.2
      _ ⟨A.obj, A.property, ⟨ea⟩⟩ f
      (CatFiberedInGroupoids.twoFibreProductSquare.{0,0,1,1} f f).swap
      (Bicategory.isTwoFibreProduct_swap
        (CatFiberedInGroupoids.isTwoFibreProduct_twoFibreProductSquare.{0,0,1,1} f f))
      D.obj A.obj D.property A.property e ea)

end AtlasRelation

end StackMHS.Descent
