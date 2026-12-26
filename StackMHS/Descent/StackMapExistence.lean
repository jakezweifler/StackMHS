module

public import StackMHS.Descent.AtlasExistence
public import StackMHS.Descent.StackMapLink

/-!
# Existence of a local lift for an arbitrary map of stacks

Pull back the target atlas over the source object space, using the
given 1-morphism to map both to the target stack. The 2-fibre product
is an algebraic space. Its first projection is smooth and surjective.
On an étale chart the canonical 2-cell supplies the required lift.
Only the source object scheme must be SFT to obtain an SFT lift.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Stack AlgebraicGeometry.Stack.GroupoidPresentation
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces

universe w

namespace StackMHS.Descent.AtlasMapSpace

open AtlasPoints
open AtlasSpace (cover cover_smooth cover_surjective object_eq pt_eq)
open scoped StackMHS.Descent.StackPresentation

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X Y : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (P : GroupoidPresentation B S hS X.val) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS Y.val) (E : SchemePresentation Q.groupoid) (f : X ⟶ Y)

/-- The canonical square of the two atlases. -/
abbrev square : Bicategory.TwoCommSq (atlasMap P ≫ f) (atlasMap Q) :=
  CatFiberedInGroupoids.twoFibreProductSquare.{0,0,1,1} (atlasMap P ≫ f) (atlasMap Q)

def cartesian : Bicategory.IsTwoFibreProduct (square P Q f) :=
  CatFiberedInGroupoids.isTwoFibreProduct_twoFibreProductSquare.{0,0,1,1}
    (atlasMap P ≫ f) (atlasMap Q)

theorem represented (hY : IsAlgebraicStack.{0,w} B S hS Y.val) :
    Stack.IsRepresentableByAlgebraicSpace B S hS (square P Q f).pt :=
  isRepresentableByAlgebraicSpace_twoFibreProduct B S hS Y (objectStack P) (objectStack Q)
    (atlasMap P ≫ f).hom (atlasMap Q).hom (isRepresentableByAlgebraicSpaces_atlasMap Q hY)
    ⟨P.groupoid.objects.obj, P.groupoid.objects.property,
      ⟨StacksRepresentableCFG.EquivalenceOver.refl _⟩⟩

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
    (e : StacksRepresentableCFG.EquivalenceOver (square P Q f).pt.val.p
      (presheafOfCategories (F ⋙ typeToCat)).p)

/-- The first projection, on the representing presheaves. -/
def fst : F ⟶ P.groupoid.objects.obj :=
  representingMap B S hS (square P Q f).pt (objectStack P) F P.groupoid.objects.obj
    e (StacksRepresentableCFG.EquivalenceOver.refl _) (square P Q f).fst

/-- The second projection, on the representing presheaves. -/
def snd : F ⟶ Q.groupoid.objects.obj :=
  representingMap B S hS (square P Q f).pt (objectStack Q) F Q.groupoid.objects.obj
    e (StacksRepresentableCFG.EquivalenceOver.refl _) (square P Q f).snd

theorem fst_smooth (hY : IsAlgebraicStack.{0,w} B S hS Y.val) (hF : IsAlgebraicSpace B S hS F) :
    Space.IsSmooth B S hS (fst P Q f e) :=
  prop_representingMap_of_hasRelativeProperty.{0,0} B S hS
    (Space.smoothMorphismProperty B S hS) (atlasMap Q)
    (isRepresentableByAlgebraicSpaces_atlasMap Q hY)
    (isRelativelySmooth_atlasMap Q hY).2 (objectStack P) (atlasMap P ≫ f)
    (square P Q f) (cartesian P Q f) F P.groupoid.objects.obj hF P.groupoid.objects.property
    e (StacksRepresentableCFG.EquivalenceOver.refl _)

theorem fst_surjective (hY : IsAlgebraicStack.{0,w} B S hS Y.val) (hF : IsAlgebraicSpace B S hS F) :
    Space.IsSurjective B S hS (fst P Q f e) :=
  prop_representingMap_of_hasRelativeProperty.{0,0} B S hS
    (Space.surjectiveMorphismProperty B S hS) (atlasMap Q)
    (isRepresentableByAlgebraicSpaces_atlasMap Q hY)
    (isRelativelySurjective_atlasMap Q hY) (objectStack P) (atlasMap P ≫ f)
    (square P Q f) (cartesian P Q f) F P.groupoid.objects.obj hF P.groupoid.objects.property
    e (StacksRepresentableCFG.EquivalenceOver.refl _)

variable {T : Over S} (hT : B.Contains T.left)
local notation "𝕋" => schemeSiteObject B hS hT
/-- The 2-cell identifies the image of the first point with the second point. -/
theorem exists_iso (t : F.obj (op 𝕋)) :
    ∃ i : f.hom.obj (pt P D hT (objects D hT ((fst P Q f e).app (op 𝕋) t))) ≅
        pt Q E hT (objects E hT ((snd P Q f e).app (op 𝕋) t)),
      Y.val.p.IsHomLift (𝟙 𝕋) i.hom := by
  obtain ⟨z, hz, rfl⟩ := PresheafOfCategories.exists_sectionOfObj e t
  rw [pt_eq, pt_eq, fst, snd]
  rw [representingMap_app_sectionOfObj e
        (StacksRepresentableCFG.EquivalenceOver.refl (objectStack P).val.p) (square P Q f).fst z hz,
      representingMap_app_sectionOfObj e
        (StacksRepresentableCFG.EquivalenceOver.refl (objectStack Q).val.p) (square P Q f).snd z hz]
  rw [object_eq P, object_eq Q]
  refine ⟨(CatFiberedInGroupoids.underlyingIso (square P Q f).iso).app z, ?_⟩
  have hi := (square P Q f).iso.hom.hom.isHomLift' z
  rw [hz] at hi
  exact hi

/-- Every scheme point of the 2-fibre product carries a local representative. -/
theorem nonempty_link (b : yoneda.obj 𝕋 ⟶ F) :
    Nonempty (MapLink f.hom P D Q E hT (cover D (fst P Q f e) hT b) (cover E (snd P Q f e) hT b)) := by
  obtain ⟨i, hi⟩ := exists_iso P D Q E f e hT (yonedaEquiv b)
  exact ⟨⟨i, hi⟩⟩

/-- The target atlas pulls back to a smooth cover of the source objects. -/
theorem exists_link (hY : IsAlgebraicStack.{0,w} B S hS Y.val) :
    ∃ (W : Over S) (hW : B.Contains W.left)
      (p : W ⟶ D.derealization.objects) (q : W ⟶ E.derealization.objects),
      Smooth p.left ∧ Surjective p.left ∧
      Nonempty (MapLink f.hom P D Q E hW p q) := by
  obtain ⟨F, hF, ⟨e⟩⟩ := represented P Q f hY
  obtain ⟨V, b, hb, hb'⟩ := hF.exists_atlas
  let W := (siteToOver B hS).obj V
  have hW : B.Contains W.left := V.left.property
  exact ⟨W, hW, cover D (fst P Q f e) hW b, cover E (snd P Q f e) hW b,
    cover_smooth D _ hW b (fst_smooth P Q f e hY hF) hb',
    cover_surjective D _ hW b (fst_surjective P Q f e hY hF) hb,
    nonempty_link P D Q E f e hW b⟩

/-- Over an affine base one may shrink the smooth cover of the source to an SFT one. -/
theorem exists_sft_link [IsAffine S] [IsSFT D.objects.hom]
    (hY : IsAlgebraicStack.{0,w} B S hS Y.val) :
    ∃ (W : Over S) (hW : B.Contains W.left)
      (p : W ⟶ D.derealization.objects) (q : W ⟶ E.derealization.objects),
      IsSFT W.hom ∧ Smooth p.left ∧ Surjective p.left ∧
      Nonempty (MapLink f.hom P D Q E hW p q) := by
  obtain ⟨W, hW, p, q, hp, hp', ⟨e⟩⟩ := exists_link P D Q E f hY
  obtain ⟨T, j, hT, ht, hf, hf', _, _⟩ := AtlasShrink.exists_sft B hS hW p p
  exact ⟨T, hT, j ≫ p, j ≫ q, ht, hf, hf', ⟨e.reindex hT j⟩⟩

end StackMHS.Descent.AtlasMapSpace
