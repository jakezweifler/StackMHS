module

public import StackMHS.Descent.AtlasSchemeCover
public import StackMHS.Descent.AtlasTransport
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapFibrewisePullback

/-!
# The tautological isomorphism on the common space of two atlases

For any scheme mapping to the algebraic space representing the
2-fibre product, the two induced chart points are isomorphic over the
identity of that scheme. Read the components of the canonical 2-cell
using the Stacks 04SW formula for maps of representing presheaves.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces
open AlgebraicGeometry.Stack AlgebraicGeometry.Stack.GroupoidPresentation

namespace StackMHS.Descent.AtlasSpace

open AtlasPoints
variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (P : GroupoidPresentation B S hS X.val) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B S hS X.val) (E : SchemePresentation Q.groupoid)

theorem object_eq {W : BigFppfOver B S hS} (v : (objectStack P).val.obj)
    (hv : (objectStack P).val.p.obj v = W) :
    (⟨W, Discrete.mk (PresheafOfCategories.sectionOfObj
      (StacksRepresentableCFG.EquivalenceOver.refl (objectStack P).val.p) v hv)⟩ :
        (objectStack P).val.obj) = v := by
  subst W
  rfl

variable {T : Over S} (hT : B.Contains T.left)
local notation "𝕋" => schemeSiteObject B hS hT

theorem pt_eq (x : P.groupoid.objects.obj.obj (op 𝕋)) :
    pt P D hT (objects D hT x) =
      (atlasMap P).hom.obj ⟨𝕋, Discrete.mk x⟩ := by
  rw [pt, sectionPt, Equiv.symm_apply_apply]
  rfl

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
    (e : StacksRepresentableCFG.EquivalenceOver (square P Q).pt.val.p
      (presheafOfCategories (F ⋙ typeToCat)).p)

/-- The two chart points of a section of the common space are vertically isomorphic. -/
theorem exists_iso (t : F.obj (op 𝕋)) :
    ∃ i : pt P D hT (objects D hT ((fst P Q e).app (op 𝕋) t)) ≅
        pt Q E hT (objects E hT ((snd P Q e).app (op 𝕋) t)),
      X.val.p.IsHomLift (𝟙 𝕋) i.hom := by
  obtain ⟨z, hz, rfl⟩ := PresheafOfCategories.exists_sectionOfObj e t
  rw [pt_eq, pt_eq, fst, snd]
  rw [representingMap_app_sectionOfObj e
        (StacksRepresentableCFG.EquivalenceOver.refl (objectStack P).val.p) (square P Q).fst z hz,
      representingMap_app_sectionOfObj e
        (StacksRepresentableCFG.EquivalenceOver.refl (objectStack Q).val.p) (square P Q).snd z hz]
  rw [object_eq P, object_eq Q]
  refine ⟨(CatFiberedInGroupoids.underlyingIso (square P Q).iso).app z, ?_⟩
  have hi := (square P Q).iso.hom.hom.isHomLift' z
  rw [hz] at hi
  exact hi

/-- In particular every chart carries a link between the two presentations. -/
theorem nonempty_link (b : yoneda.obj 𝕋 ⟶ F) :
    Nonempty (Link P D Q E hT (cover D (fst P Q e) hT b) (cover E (snd P Q e) hT b)) := by
  obtain ⟨i, hi⟩ := exists_iso P D Q E hT e (yonedaEquiv b)
  exact ⟨⟨i, hi⟩⟩

end StackMHS.Descent.AtlasSpace
