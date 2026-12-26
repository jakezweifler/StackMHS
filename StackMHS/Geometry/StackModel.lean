module

public import StackMHS.Geometry.AtlasCanonical
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothPresentationExistence

/-!
# Scheme models for stack cohomology

A model consists of a Stacks groupoid presentation with schemes of
objects and arrows separated and of finite type over the base. The
constructor below starts instead from a smooth surjective atlas and
a scheme representing its self-intersection. We use the self-intersection
presentation of Stacks 04T4 and 04T5, as in the proof of 04T3 in
AxiomMath/Stacks, retaining the two specified schemes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.PresheafOfCategories AlgebraicGeometry
open AlgebraicGeometry.Stack
open GroupoidInAlgebraicSpaces (SchemePresentation)
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}

/-- Geometric presentation data, with no cohomology or descent fields. -/
structure SchemeModel (X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)) where
  presentation : GroupoidPresentation B S hS X.val
  schemes : SchemePresentation presentation.groupoid
  [objectsSFT : IsSFT schemes.objects.hom]
  [arrowsSFT : IsSFT schemes.arrows.hom]

namespace SchemeModel

attribute [instance] objectsSFT arrowsSFT

variable {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (hX : IsAlgebraicStack.{0,w} B S hS X.val)
    {U R : Over S} [IsSFT U.hom] [IsSFT R.hom]
    (hU : B.Contains U.left) (hR : B.Contains R.left)
    (f : schemeFibredCategory B S hS (Space.schemeSiteObject B hS hU) ⟶ X)
    (hf : Stack.IsRepresentableByAlgebraicSpaces B S hS f.hom)
    (hsm : HasRelativeProperty.{0,0,1,0} B S hS (Space.smoothMorphismProperty B S hS) f hf)
    (hsur : HasRelativeProperty.{0,0,1,0} B S hS (Space.surjectiveMorphismProperty B S hS) f hf)

/-- The stack of pairs of atlas points and an isomorphism between their images. -/
abbrev relation := SelfIntersection.relation B S hS
  (schemeFibredCategory B S hS (Space.schemeSiteObject B hS hU)) X f.hom

/-- Representation of the relation by the given scheme of arrows. -/
abbrev RepresentsRelation :=
  StacksRepresentableCFG.EquivalenceOver (relation hU f).val.p
    (presheafOfCategories (yoneda.obj (Space.schemeSiteObject B hS hR) ⋙ typeToCat)).p

/-- The scheme atlas and its self-intersection suffice to build the model. -/
def ofAtlas (e : RepresentsRelation hU hR f) : SchemeModel X := by
  let W := Space.schemeSiteObject B hS hU
  let Z := Space.schemeSiteObject B hS hR
  let A : AlgebraicSpaces B S hS := ⟨yoneda.obj W, isAlgebraicSpace_yoneda B S hS W⟩
  let D : AlgebraicSpaces B S hS := ⟨yoneda.obj Z, isAlgebraicSpace_yoneda B S hS Z⟩
  let ea := sliceElementsEquivalenceOver W
  let L := SelfIntersection.selfIntersectionPresentation (U := A) (R := D)
    (𝒰 := schemeFibredCategory B S hS W) (𝒳 := X) (f := f.hom) ea e hX
  let G := GroupoidInAlgebraicSpaces.changeBase ((isTerminal_baseSpace B S hS).from L.base)
    L.groupoid
  let P : GroupoidPresentation B S hS X.val :=
    { groupoid := G
      smooth := ⟨SelfIntersection.isSmooth_selfIntersectionPresentation_source
          (U := A) (R := D) (F := f) ea e hf hsm hX,
        SelfIntersection.isSmooth_selfIntersectionPresentation_target
          (U := A) (R := D) (F := f) ea e hf hsm hX⟩
      equivalence := by
        let c := (SelfIntersection.exists_equivalenceOver_canonicalMap_of_isSmooth
          (U := A) (R := D) (f := f) ea e hX hsm hsur).choose
        dsimp only [G]
        rw [GroupoidInAlgebraicSpaces.quotientStack_changeBase]
        exact c }
  exact { presentation := P
          schemes := ⟨U, R, hU, hR, Iso.refl _, Iso.refl _⟩
          objectsSFT := inferInstanceAs (IsSFT U.hom)
          arrowsSFT := inferInstanceAs (IsSFT R.hom) }

/-- The localized groupoid presented by the model. -/
abbrev localized (M : SchemeModel X) :=
  Descent.AtlasSpace.localizedModel M.presentation M.schemes

end SchemeModel

end StackMHS
