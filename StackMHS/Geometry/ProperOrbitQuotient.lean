/-
The transport of the quotient atlas adapts AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/Stacks/PresentationAtlasSmallUniverse.lean,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb, Apache License 2.0.
Here we use étaleness and the scheme representing the chart.
-/
module

public import StackMHS.Geometry.ProperOrbitModel
public import StackMHS.Descent.QuotientRealization

/-!
# Proper groupoids from proper quotient stacks

The quotient of an étale scheme groupoid is Deligne–Mumford.
Properness of the actual fppf quotient over ℂ implies properness of
the joint endpoint map of the given groupoid, and compactness of its
analytic orbit space. No properness of its chart is needed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open AlgebraicGeometry.Stack.GroupoidPresentation
open Stacks.Groupoids StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Descent.StackQuotient

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} (hS : B.Contains S)
    {G : GroupoidScheme S} (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    [Etale G.source.left]

attribute [local implicit_reducible] liftedObjectSpace liftedSpace liftedFibredCategory

set_option maxHeartbeats 1200000 in
/-- The quotient of an étale groupoid is a DM stack, using the
scheme of objects as its relatively étale surjective atlas. -/
theorem isDeligneMumford :
    IsDeligneMumfordStack.{0,w} B S hS (stack.{w} hS hU hR).val.val := by
  let P := presentation.{w} hS hU hR
  let X := stack.{w} hS hU hR
  let W := Space.schemeSiteObject B hS hU
  have hs : Space.IsEtale B S hS P.groupoid.source.hom :=
    (Space.isEtale_iff_presheaf_of_yoneda B S hS
      (yoneda.map (Space.schemeSiteMap B hS hR hU G.source))).mpr
    ((Space.presheaf_yoneda_map_etale_iff B S hS (Space.schemeSiteMap B hS hR hU G.source)).mpr
      (inferInstanceAs (Etale G.source.left)))
  have he := QuotientAtlas.hasRelativeProperty.{0,0} (quotientAtlasPresentation P X.property)
    (Space.etaleMorphisms B S hS) hs
  have := isEquivalence_liftedFibredCategoryUp P.groupoid.objects
  have ha : IsRelativelyEtale B S hS (atlasMap P) :=
    ⟨isRepresentableByAlgebraicSpaces_atlasMap P X.property,
      hasRelativeProperty_of_equivalences.{0,0,1,1,1,0} B S hS
        (Space.etaleMorphisms B S hS) (atlasMap P)
        (quotientStackProjectionHom P.groupoid) (liftedFibredCategoryUp P.groupoid.objects)
        (inverseBasedFunctor P) (atlasComparison P)
        (isRepresentableByAlgebraicSpaces_projection P X.property)
        (isRepresentableByAlgebraicSpaces_atlasMap P X.property) he⟩
  let e := PresheafOfCategories.sliceElementsEquivalenceOver W
  let k : schemeFibredCategory B S hS W ⟶ objectStack P :=
    (CatFiberedInGroupoids.homEquivBasedFunctor _ _).symm ⟨e.hom.functor, e.hom.w⟩
  have hk : k.hom.toFunctor.IsEquivalence := e.toEquivalence.isEquivalence_functor
  have hk' : (BasedFunctor.id X.val.val).toFunctor.IsEquivalence :=
    inferInstanceAs (Functor.IsEquivalence (𝟭 X.val.val.obj))
  have ht := isRelativelyEtale_of_isEquivalence_comp B S hS k (atlasMap P) hk ha
  have hu := hasRelativeProperty_of_equivalences.{0,0,0,1,1,0} B S hS
    (Space.surjectiveMorphismProperty B S hS) (k ≫ atlasMap P) (atlasMap P) k.hom
    (BasedFunctor.id X.val.val) (Iso.refl _) ha.1 ht.1
    (isRelativelySurjective_atlasMap P X.property)
  exact ⟨X.property, X.val.property, W, k ≫ atlasMap P, ht.1,
    fun V y hy F hF h => ⟨hu V y hy F hF h, ht.2 V y hy F hF h⟩⟩

section Proper

variable {h : B.Contains (Sp ℂ)} {A : GroupoidScheme (Sp ℂ)}
    (u : B.Contains A.objects.left) (r : B.Contains A.arrows.left)
    [Etale A.source.left] [IsSFT A.objects.hom] [IsSFT A.arrows.hom]

attribute [local implicit_reducible] schemes presentation
  GroupoidInAlgebraicSpaces.SchemePresentation.derealization
  GroupoidInAlgebraicSpaces.SchemePresentation.groupoidObject
  GroupoidScheme.ofGroupoidObject Bicategory.InducedBicategory Deformation.GroupoidObject.ofUniversal

set_option maxHeartbeats 1200000 in
/-- Geometric hypotheses for analytic duality from properness of
the fppf quotient of the specified étale presentation. -/
theorem properOrbit (hp : AlgebraicStacks.IsProper B (Sp ℂ) h
    (structureMorphism B (Sp ℂ) h (stack.{w} h u r))) :
    AlgebraicGeometry.IsProper (endpoints A).hom ∧
      CompactSpace (Orbit A (Sp.pt (RingHom.id ℂ))) := by
  let X := DMStack.ofStack (stack.{w} h u r) hp.2.1 (isDeligneMumford.{w} h u r) hp.1
  obtain ⟨hpr, hc⟩ := DMStack.properOrbitModel X hp (model.{w} h u r)
  let G' := recovered.{w} h u r
  have : IsSFT G'.objects.hom := inferInstanceAs (IsSFT A.objects.hom)
  have : IsSFT G'.arrows.hom := inferInstanceAs (IsSFT A.arrows.hom)
  have hs : source G' = source A := congrArg mapOver (source_eq.{w} h u r)
  have ht : target G' = target A := congrArg mapOver (target_eq.{w} h u r)
  constructor
  · change AlgebraicGeometry.IsProper (endpoints G').hom at hpr
    rwa [endpoints, hs, ht] at hpr
  · let b := Sp.pt (RingHom.id ℂ)
    have he : orbitSetoid G' b = orbitSetoid A b := by
      refine Setoid.ext fun x y => ?_
      change (∃ a : (arrows G').pt b, (source G').pt a = x ∧ (target G').pt a = y) ↔
        (∃ a : (arrows A).pt b, (source A).pt a = x ∧ (target A).pt a = y)
      rw [hs, ht]
      rfl
    change CompactSpace (Quotient (orbitSetoid A b))
    rw [← he]
    exact hc

end Proper

end StackMHS.Descent.StackQuotient
