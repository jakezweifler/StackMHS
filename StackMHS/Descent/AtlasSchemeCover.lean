module

public import StackMHS.Descent.AtlasSpace
public import StackMHS.Descent.AtlasPoints

/-!
# Scheme covers of a smooth surjection of algebraic spaces

Use the chart definition of smoothness (Stacks 03ZC) and the
point-set definition of surjectivity (03H5) to pass from a space
to an arbitrary étale atlas and a scheme representing the target.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces

namespace StackMHS.Descent.AtlasSpace

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
    {Z : AlgebraicSpaces B S hS} {G : GroupoidInAlgebraicSpaces B S hS Z}
    (D : SchemePresentation G) (a : F ⟶ G.objects.obj)
    {T : Over S} (hT : B.Contains T.left)

local notation "𝕋" => schemeSiteObject B hS hT
local notation "𝕌" => schemeSiteObject B hS D.containsObjects
variable (b : yoneda.obj (schemeSiteObject B hS hT) ⟶ F)

/-- The composite morphism to the scheme representing the object space. -/
def cover : T ⟶ D.derealization.objects :=
  AtlasPoints.objects D hT (a.app (op 𝕋) (yonedaEquiv b))

theorem yoneda_cover :
    yoneda.map (schemeSiteMap B hS hT D.containsObjects (cover D a hT b)) =
      b ≫ a ≫ D.objectsIso.hom := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp]
  rfl

theorem cover_smooth (ha : IsSmooth B S hS a)
    (hb : (MorphismProperty.inverseImage (@Etale : MorphismProperty Scheme)
        (BigFppfOver.toScheme B S hS)).presheaf b) :
    Smooth (cover D a hT b).left := by
  apply ha _ _ b D.objectsIso.inv
    (schemeSiteMap B hS hT D.containsObjects (cover D a hT b))
    hb (presheaf_etale_of_iso B S hS D.objectsIso.symm)
  rw [yoneda_cover]
  simp

theorem cover_surjective (ha : IsSurjective B S hS a)
    (hb : (MorphismProperty.inverseImage (@Surjective : MorphismProperty Scheme)
        (BigFppfOver.toScheme B S hS)).presheaf b) :
    Surjective (cover D a hT b).left := by
  let f := schemeSiteMap B hS hT D.containsObjects (cover D a hT b)
  have he : IsSurjective B S hS D.objectsIso.hom := by
    intro y
    refine ⟨pointsMap B S hS _ D.objectsIso.inv y, ?_⟩
    change (pointsMap B S hS _ D.objectsIso.hom ∘ pointsMap B S hS _ D.objectsIso.inv) y = y
    rw [← pointsMap_comp, D.objectsIso.inv_hom_id, pointsMap_id]
    rfl
  have hf : IsSurjective B S hS (yoneda.map f) := by
    rw [show yoneda.map f = _ from yoneda_cover D a hT b]
    exact isSurjective_comp B S hS (isSurjective_of_presheafSurjective B S hS b hb)
      (isSurjective_comp B S hS ha he)
  change Surjective ((BigFppfOver.toScheme B S hS).map f)
  rw [AlgebraicGeometry.surjective_iff]
  intro y
  obtain ⟨z, hz⟩ := hf ((schemePointRepresentative B S hS 𝕌 y).class B S hS (yoneda.obj 𝕌))
  refine ⟨pointsToScheme B S hS 𝕋 z, ?_⟩
  rw [← pointsToScheme_pointsMap, hz]
  exact schemePointRepresentative_point B S hS 𝕌 y

end StackMHS.Descent.AtlasSpace
