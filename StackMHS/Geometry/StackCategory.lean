module

public import StackMHS.Geometry.StackModel
public import StackMHS.Descent.StackMap
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The category of algebraic stacks admitting SFT models

Objects are actual algebraic stacks on the fixed big fppf site, with
a proof that a scheme model exists. Morphisms are 1-morphisms modulo
2-isomorphism. Over an affine base this category has a functor to the
localized category of presentations, independent of the choices up to
canonical natural isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Stack
open StackMHS.Descent.AtlasSpace
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS

/-- An algebraic stack for which a separated finite-type groupoid
scheme presentation exists. The model itself is not part of the data. -/
structure SFTStack (B : BigFppfSite.{0}) (S : Scheme.{0}) (hS : B.Contains S) where
  stack : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)
  algebraic : IsAlgebraicStack.{0,w} B S hS stack.val
  hasModel : Nonempty (SchemeModel stack)

namespace SFTStack

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X Y Z : SFTStack.{w} B S hS}

/-- Isomorphism classes of morphisms of categories fibered in groupoids. -/
abbrev Hom (X Y : SFTStack.{w} B S hS) :=
  Quotient (isIsomorphicSetoid (X.stack ⟶ Y.stack))

def compose (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quotient.map₂ (fun a b => a ≫ b) (by
    intro a a' ha b b' hb
    obtain ⟨i⟩ := ha
    obtain ⟨j⟩ := hb
    exact ⟨(Bicategory.whiskerRightIso i b) ≪≫ Bicategory.whiskerLeftIso a' j⟩) f g

instance : Category (SFTStack.{w} B S hS) where
  Hom := Hom
  id X := Quotient.mk _ (𝟙 X.stack)
  comp := compose
  id_comp := by
    intro X Y f
    induction f using Quotient.inductionOn with
    | _ f => exact Quotient.sound ⟨Bicategory.leftUnitor f⟩
  comp_id := by
    intro X Y f
    induction f using Quotient.inductionOn with
    | _ f => exact Quotient.sound ⟨Bicategory.rightUnitor f⟩
  assoc := by
    intro X Y Z T f g h
    induction f using Quotient.inductionOn with
    | _ f =>
      induction g using Quotient.inductionOn with
      | _ g =>
        induction h using Quotient.inductionOn with
        | _ h => exact Quotient.sound ⟨Bicategory.associator f g h⟩

/-- Pass to the class of a genuine morphism of stacks. -/
def ofMap (f : X.stack ⟶ Y.stack) : X ⟶ Y := Quotient.mk _ f

theorem ofMap_eq_iff {f g : X.stack ⟶ Y.stack} :
    ofMap (X := X) (Y := Y) f = ofMap g ↔ Nonempty (f ≅ g) :=
  ⟨Quotient.exact, fun h => by
    change Quotient.mk (isIsomorphicSetoid _) f = Quotient.mk _ g
    exact Quotient.sound h⟩

@[simp] theorem ofMap_id (X : SFTStack.{w} B S hS) :
    ofMap (𝟙 X.stack) = 𝟙 X := rfl

theorem ofMap_comp (f : X.stack ⟶ Y.stack) (g : Y.stack ⟶ Z.stack) :
    ofMap (X := X) (Y := Z) (f ≫ g) = ofMap f ≫ ofMap g := rfl

variable [IsAffine S]

/-- The morphism in the localization, in arbitrary models of both ends. -/
def represented (D : SchemeModel X.stack) (E : SchemeModel Y.stack) (f : X ⟶ Y) :
    D.localized ⟶ E.localized :=
  Quotient.lift (fun a => modelMap D.presentation D.schemes E.presentation E.schemes a Y.algebraic)
    (fun _ _ h => modelMap_eq_of_iso D.presentation D.schemes E.presentation E.schemes
      Y.algebraic (Classical.choice h)) f

theorem represented_comp (D : SchemeModel X.stack) (E : SchemeModel Y.stack)
    (F : SchemeModel Z.stack) (f : X ⟶ Y) (g : Y ⟶ Z) :
    represented D E f ≫ represented E F g = represented D F (f ≫ g) := by
  induction f using Quotient.inductionOn with
  | _ f =>
    induction g using Quotient.inductionOn with
    | _ g =>
      exact modelMap_comp D.presentation D.schemes E.presentation E.schemes
        F.presentation F.schemes f g Y.algebraic Z.algebraic

theorem represented_id (D : SchemeModel X.stack) :
    represented D D (𝟙 X) = 𝟙 D.localized :=
  modelMap_id D.presentation D.schemes X.algebraic

variable (M N : ∀ T : SFTStack.{w} B S hS, SchemeModel T.stack)

/-- Resolving each object by any model gives a functor. -/
def resolve : SFTStack.{w} B S hS ⥤ Presentation.Localized S where
  obj T := (M T).localized
  map {T U} f := represented (M T) (M U) f
  map_id T := represented_id (M T)
  map_comp f g := (represented_comp _ _ _ f g).symm

def changeAt (T : SFTStack.{w} B S hS) : (M T).localized ≅ (N T).localized where
  hom := represented (M T) (N T) (𝟙 T)
  inv := represented (N T) (M T) (𝟙 T)
  hom_inv_id := by rw [represented_comp, Category.id_comp, represented_id]
  inv_hom_id := by rw [represented_comp, Category.id_comp, represented_id]

/-- Comparison of two resolutions. -/
def change : resolve M ≅ resolve N :=
  NatIso.ofComponents (changeAt M N)
    (by
      intro T U f
      change represented (M T) (M U) f ≫ represented (M U) (N U) (𝟙 U) =
        represented (M T) (N T) (𝟙 T) ≫ represented (N T) (N U) f
      rw [represented_comp, represented_comp, Category.comp_id, Category.id_comp])

/-- The induced arrow on models for the identity map is the inverse
of the canonical comparison, which was oriented for pullback. -/
theorem represented_identity (D E : SchemeModel X.stack) :
    represented D E (𝟙 X) =
      (canonicalIso D.presentation D.schemes E.presentation E.schemes X.algebraic).inv := by
  obtain ⟨W, hW, p, q, hw, hp, hp', hq, hq', ⟨e⟩⟩ :=
    exists_sft_link D.presentation D.schemes E.presentation E.schemes X.algebraic
  rw [canonicalIso_eq _ _ _ _ X.algebraic e]
  exact modelMap_eq_inv D.presentation D.schemes E.presentation E.schemes X.algebraic e

theorem change_trans (L : ∀ T : SFTStack.{w} B S hS, SchemeModel T.stack) :
    change M N ≪≫ change N L = change M L := by
  apply Iso.ext
  apply NatTrans.ext
  funext T
  change represented (M T) (N T) (𝟙 T) ≫ represented (N T) (L T) (𝟙 T) =
    represented (M T) (L T) (𝟙 T)
  rw [represented_comp, Category.id_comp]

/-- One resolution for use as the default implementation. -/
def model (T : SFTStack.{w} B S hS) : SchemeModel T.stack := Classical.choice T.hasModel

/-- The stack is sent to the localization, with no assigned chart as input. -/
def toPresentation : SFTStack.{w} B S hS ⥤ Presentation.Localized S := resolve model

end SFTStack

end StackMHS
