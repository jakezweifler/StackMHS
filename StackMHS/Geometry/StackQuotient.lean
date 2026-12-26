module

public import StackMHS.Descent.QuotientRealization
public import StackMHS.Geometry.StackCategory

/-!
# Comparing the quotient stack and its original groupoid

The stack has a default presentation used by `SFTStack.toPresentation`.
For a quotient, the specified smooth groupoid gives a second one.
Compare through the tautological presentation of the fppf quotient.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.AtlasSpace StackMHS.Descent.StackQuotient

universe w

namespace StackMHS.SFTStack

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X Y : SFTStack.{w} B S hS}

section Models

variable [IsAffine S]

/-- Identify a specified model with the one selected by the functor. -/
def fromModel (X : SFTStack.{w} B S hS) (D : SchemeModel X.stack) :
    D.localized ≅ toPresentation.obj X where
  hom := represented D X.model (𝟙 X)
  inv := represented X.model D (𝟙 X)
  hom_inv_id := by erw [represented_comp, Category.id_comp, represented_id]
  inv_hom_id := by
    erw [represented_comp, Category.id_comp, represented_id]
    rfl

theorem fromModel_eq (X : SFTStack.{w} B S hS) (D : SchemeModel X.stack) :
    fromModel X D =
      canonicalIso X.model.presentation X.model.schemes D.presentation D.schemes X.algebraic := by
  apply Iso.ext
  change represented D X.model (𝟙 X) = _
  rw [represented_identity, ← canonicalIso_symm]
  rfl

@[reassoc] theorem fromModel_natural (D : SchemeModel X.stack) (E : SchemeModel Y.stack)
    (f : X ⟶ Y) :
    (fromModel X D).hom ≫ toPresentation.map f =
      represented D E f ≫ (fromModel Y E).hom := by
  change represented D X.model (𝟙 X) ≫ represented X.model Y.model f =
    represented D E f ≫ represented E Y.model (𝟙 Y)
  rw [represented_comp, represented_comp, Category.id_comp, Category.comp_id]

end Models

variable (hS : B.Contains S) {G H : GroupoidScheme S}
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    [Smooth G.source.left] [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- The Stacks algebraic stack quotient of a smooth groupoid of SFT schemes. -/
def quotient : SFTStack.{w} B S hS :=
  ⟨(Descent.StackQuotient.stack.{w} hS hU hR).val,
    (Descent.StackQuotient.stack.{w} hS hU hR).property,
    ⟨Descent.StackQuotient.model.{w} hS hU hR⟩⟩

/-- The original presentation computes the stack's image in the localization. -/
def quotientIso [IsAffine S] :
    (Presentation.project S).obj (Presentation.of G) ≅
      toPresentation.obj (quotient.{w} hS hU hR) :=
  modelIso.{w} hS hU hR ≪≫
    fromModel (quotient.{w} hS hU hR) (Descent.StackQuotient.model.{w} hS hU hR)

variable (hV : B.Contains H.objects.left) (hA : B.Contains H.arrows.left)
    [Smooth H.source.left] [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- The class of the map of quotient stacks induced by a groupoid homomorphism. -/
def quotientMap (f : GroupoidScheme.Hom G H) :
    quotient.{w} hS hU hR ⟶ quotient.{w} hS hV hA :=
  ofMap (Descent.StackQuotient.map.{w} hS hU hR hV hA f)

end StackMHS.SFTStack
