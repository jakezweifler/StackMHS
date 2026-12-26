module

public import StackMHS.Hodge.AtlasCanonical
public import StackMHS.Geometry.StackCategory

/-!
# A contravariant mixed Hodge functor on algebraic stacks with scheme models

The groups are defined by the stable Betti cohomology of a nerve.
A model is required to exist, but the functor does not require the user
to choose one. Any single presentation gives the same cohomology by a
canonical comparison, compatible with pullback. The functor descends
to the category of stacks and maps modulo 2-isomorphism.

An identification with intrinsic stack Betti cohomology is separate.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open StackMHS.Descent.AtlasSpace StackMHS.PresentedStack
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.SFTStack

variable {B : BigFppfSite.{0}} {K : Type} [Field K] {hS : B.Contains (Sp K)}
    (s : K →+* ℂ) (i : ℤ)
    {X Y Z : SFTStack.{w} B (Sp K) hS}

/-- Mixed Hodge structures on ordinary stack cohomology computed by nerves. -/
def ordinary : (SFTStack.{w} B (Sp K) hS)ᵒᵖ ⥤ MHSCat.{0} :=
  toPresentation.op ⋙ Presentation.localized s i

abbrev H (X : SFTStack.{w} B (Sp K) hS) : MHSCat.{0} := (ordinary s i).obj (op X)

/-- Pullback along a 1-morphism of stacks. -/
def pull (f : X.stack ⟶ Y.stack) : H s i Y ⟶ H s i X :=
  (ordinary s i).map (ofMap (X := X) (Y := Y) f).op

@[simp] theorem pull_id (X : SFTStack.{w} B (Sp K) hS) :
    pull s i (𝟙 X.stack) = 𝟙 (H s i X) :=
  (ordinary s i).map_id (op X)

theorem pull_comp (f : X.stack ⟶ Y.stack) (g : Y.stack ⟶ Z.stack) :
    pull (X := X) (Y := Z) s i (f ≫ g) = pull s i g ≫ pull s i f :=
  (ordinary s i).map_comp (ofMap (X := Y) (Y := Z) g).op (ofMap (X := X) (Y := Y) f).op

theorem pull_eq_of_iso {f g : X.stack ⟶ Y.stack} (e : f ≅ g) :
    pull (X := X) (Y := Y) s i f = pull s i g := by
  unfold pull
  rw [ofMap_eq_iff.mpr ⟨e⟩]

/-- Cohomology in a single specified model. -/
abbrev inModel (D : SchemeModel X.stack) : MHSCat.{0} :=
  cohomology s i D.presentation D.schemes

/-- The explicit map in any two models. -/
def modelPull (D : SchemeModel X.stack) (E : SchemeModel Y.stack) (f : X ⟶ Y) :
    inModel s i E ⟶ inModel s i D :=
  (Presentation.localized s i).map (represented D E f).op

theorem modelPull_comp (D : SchemeModel X.stack) (E : SchemeModel Y.stack)
    (F : SchemeModel Z.stack) (f : X ⟶ Y) (g : Y ⟶ Z) :
    modelPull s i D F (f ≫ g) = modelPull s i E F g ≫ modelPull s i D E f := by
  unfold modelPull
  rw [← represented_comp D E F, op_comp]
  exact (Presentation.localized s i).map_comp (represented E F g).op (represented D E f).op

/-- Identity pullback between two models is precisely the canonical comparison. -/
theorem modelPull_id (D E : SchemeModel X.stack) :
    modelPull s i D E (𝟙 X) =
      (canonical s i E.presentation E.schemes D.presentation D.schemes X.algebraic).hom := by
  unfold modelPull
  rw [represented_identity, ← canonicalIso_symm]
  rfl

/-- Any one scheme model canonically computes the functor value. -/
def inModelIso (X : SFTStack.{w} B (Sp K) hS) (D : SchemeModel X.stack) :
    H s i X ≅ inModel s i D :=
  canonical s i X.model.presentation X.model.schemes D.presentation D.schemes X.algebraic

theorem inModelIso_hom (X : SFTStack.{w} B (Sp K) hS) (D : SchemeModel X.stack) :
    (inModelIso s i X D).hom = modelPull s i D X.model (𝟙 X) :=
  (modelPull_id s i D X.model).symm

theorem inModelIso_natural (D : SchemeModel X.stack) (E : SchemeModel Y.stack)
    (f : X ⟶ Y) :
    (ordinary s i).map f.op ≫ (inModelIso s i X D).hom =
      (inModelIso s i Y E).hom ≫ modelPull s i D E f := by
  rw [inModelIso_hom, inModelIso_hom]
  change modelPull s i X.model Y.model f ≫ modelPull s i D X.model (𝟙 X) =
    modelPull s i E Y.model (𝟙 Y) ≫ modelPull s i D E f
  rw [← modelPull_comp, ← modelPull_comp, Category.id_comp, Category.comp_id]

theorem inModelIso_trans (X : SFTStack.{w} B (Sp K) hS) (D E : SchemeModel X.stack) :
    inModelIso s i X D ≪≫
      canonical s i D.presentation D.schemes E.presentation E.schemes X.algebraic =
        inModelIso s i X E :=
  canonical_trans s i _ _ _ _ _ _ X.algebraic

/-- Every Hⁱ has weights between 0 and 2i. -/
theorem weight_bounds (X : SFTStack.{w} B (Sp K) hS) :
    (H s i X).str.W (-1) = ⊥ ∧ (H s i X).str.W (2 * i) = ⊤ :=
  weights s i X.model.presentation X.model.schemes

end StackMHS.SFTStack
