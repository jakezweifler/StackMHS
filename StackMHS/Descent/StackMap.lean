module

public import StackMHS.Descent.StackMapExistence
public import StackMHS.Descent.StackMapSpan

/-!
# Functoriality on actual algebraic stack maps

For a 1-morphism from one presented stack to another, evaluate a
local lift on the universal objects and arrows of the source atlas.
The resulting span, inverted on the left in the localization of
groupoid schemes, represents the map independently of every choice.
The assignment is covariant, preserves identities and composition
and identifies 2-isomorphic 1-morphisms. For the identity stack map
across two presentations, it recovers the change-of-atlas comparison
in the direction opposite to the cohomological convention.

Both presentations must be by SFT schemes over an affine base. We
need algebraicity of the target to construct local lifts.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Stack AlgebraicGeometry.GroupoidInAlgebraicSpaces

universe w z

namespace StackMHS.Descent.AtlasSpace

open AtlasPoints
open scoped StackMHS.Descent.StackPresentation

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S} [IsAffine S]
    {X Y Z : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (P : GroupoidPresentation B S hS X.val) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS Y.val) (E : SchemePresentation Q.groupoid)
    [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom]

local notation "π" => Presentation.project S
local notation "A" => Presentation.of D.derealization
local notation "C" => Presentation.of E.derealization

theorem exists_modelMap (f : X ⟶ Y) (hY : IsAlgebraicStack.{0,w} B S hS Y.val) :
    ∃ φ : (π).obj A ⟶ (π).obj C, ∀ {W : Over S} {hW : B.Contains W.left}
      {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}
      [IsSFT W.hom] [Smooth p.left] [Surjective p.left] (e : MapLink f.hom P D Q E hW p q),
      φ = e.modelMap := by
  obtain ⟨W, hW, p, q, hw, hp, hp', ⟨e⟩⟩ := AtlasMapSpace.exists_sft_link P D Q E f hY
  exact ⟨e.modelMap, fun d => e.modelMap_eq d⟩

/-- A stack morphism induces a map of localized scheme presentations. -/
def modelMap (f : X ⟶ Y) (hY : IsAlgebraicStack.{0,w} B S hS Y.val) :
    (π).obj A ⟶ (π).obj C :=
  (exists_modelMap P D Q E f hY).choose

/-- Compute the map from any smooth surjective lift of the source chart. -/
theorem modelMap_eq (f : X ⟶ Y) (hY : IsAlgebraicStack.{0,w} B S hS Y.val)
    {W : Over S} {hW : B.Contains W.left}
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}
    [IsSFT W.hom] [Smooth p.left] [Surjective p.left] (e : MapLink f.hom P D Q E hW p q) :
    modelMap P D Q E f hY = e.modelMap :=
  (exists_modelMap P D Q E f hY).choose_spec e

/-- The map on models commutes with any representing square of groupoid schemes. -/
theorem modelMap_spec (f : X ⟶ Y) (hY : IsAlgebraicStack.{0,w} B S hS Y.val)
    {K : Presentation S} (hO : B.Contains K.groupoid.objects.left)
    (hA : B.Contains K.groupoid.arrows.left) (a : K ⟶ A) (b : K ⟶ C)
    (d : MapSquare f.hom P D Q E (Presentation.hom a) (Presentation.hom b)) :
    (π).map a ≫ modelMap P D Q E f hY = (π).map b := by
  obtain ⟨W, hW, p, q, hw, hp, hp', ⟨e⟩⟩ := AtlasMapSpace.exists_sft_link P D Q E f hY
  rw [modelMap_eq P D Q E f hY e]
  exact e.modelMap_spec hO hA a b d

/-- 2-isomorphic 1-morphisms induce equal maps. -/
theorem modelMap_eq_of_iso {f g : X ⟶ Y} (hY : IsAlgebraicStack.{0,w} B S hS Y.val)
    (i : f ≅ g) : modelMap P D Q E f hY = modelMap P D Q E g hY := by
  obtain ⟨W, hW, p, q, hw, hp, hp', ⟨e⟩⟩ := AtlasMapSpace.exists_sft_link P D Q E f hY
  obtain ⟨V, hV, u, v, hv, hu, hu', ⟨d⟩⟩ := AtlasMapSpace.exists_sft_link P D Q E g hY
  rw [modelMap_eq P D Q E f hY e, modelMap_eq P D Q E g hY d]
  exact e.modelMap_eq_of_iso d (CatFiberedInGroupoids.underlyingIso i) i.hom.hom.isHomLift'

/-- Composition of 1-morphisms agrees with composition in the localization. -/
theorem modelMap_comp (R : GroupoidPresentation B S hS Z.val) (F : SchemePresentation R.groupoid)
    [IsSFT F.objects.hom] [IsSFT F.arrows.hom] (f : X ⟶ Y) (g : Y ⟶ Z)
    (hY : IsAlgebraicStack.{0,w} B S hS Y.val) (hZ : IsAlgebraicStack.{0,z} B S hS Z.val) :
    modelMap P D Q E f hY ≫ modelMap Q E R F g hZ = modelMap P D R F (f ≫ g) hZ := by
  obtain ⟨W, hW, p, q, hw, hp, hp', ⟨e⟩⟩ := AtlasMapSpace.exists_sft_link P D Q E f hY
  obtain ⟨V, hV, u, v, hv, hu, hu', ⟨d⟩⟩ := AtlasMapSpace.exists_sft_link Q E R F g hZ
  obtain ⟨T, hT, a, b, ht, ha, ha', ⟨c⟩⟩ := AtlasMapSpace.exists_sft_link P D R F (f ≫ g) hZ
  rw [modelMap_eq P D Q E f hY e, modelMap_eq Q E R F g hZ d, modelMap_eq P D R F (f ≫ g) hZ c]
  exact e.modelMap_comp d c

/-- The identity between two presentations is change of chart. -/
theorem modelMap_eq_inv (R : GroupoidPresentation B S hS X.val) (F : SchemePresentation R.groupoid)
    [IsSFT F.objects.hom] [IsSFT F.arrows.hom] (hX : IsAlgebraicStack.{0,w} B S hS X.val)
    {T : Over S} {hT : B.Contains T.left}
    {u : T ⟶ D.derealization.objects} {v : T ⟶ F.derealization.objects}
    [IsSFT T.hom] [Smooth u.left] [Surjective u.left] [Smooth v.left] [Surjective v.left]
    (e : Link P D R F hT u v) : modelMap P D R F (𝟙 X) hX = e.modelIso.inv := by
  obtain ⟨W, hW, p, q, hw, hp, hp', ⟨d⟩⟩ := AtlasMapSpace.exists_sft_link P D R F (𝟙 X) hX
  rw [modelMap_eq P D R F (𝟙 X) hX d]
  exact MapLink.modelMap_eq_inv d e

/-- The identity on a stack acts by the identity in every presentation. -/
theorem modelMap_id (hX : IsAlgebraicStack.{0,w} B S hS X.val) :
    modelMap P D P D (𝟙 X) hX = 𝟙 ((π).obj A) := by
  obtain ⟨W, hW, p, q, hw, hp, hp', hq, hq', ⟨e⟩⟩ := exists_sft_link P D P D hX
  rw [modelMap_eq_inv P D P D hX e, e.modelIso_self, Iso.refl_inv]

end StackMHS.Descent.AtlasSpace
