module

public import StackMHS.Boundary.AtlasInterior
public import StackMHS.Geometry.PD.Smooth
public import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.GroupoidInverse

/-!
# Inversion and the two maps of the open pair

For an invariant open, both the source and target squares are cartesian.
Inversion interchanges them. Consequently, if source is proper étale,
both of its restrictions to the open groupoid are proper étale as well.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.arrows.hom]

/-- Inversion as an isomorphism in the category of SFT schemes. -/
def inverseIso : arrows G ≅ arrows G where
  hom := mapOver G.inverse
  inv := mapOver G.inverse
  hom_inv_id := by rw [← mapOver_comp, groupoidInverse_involutive, mapOver_id]
  inv_hom_id := by rw [← mapOver_comp, groupoidInverse_involutive, mapOver_id]

variable [IsSFT G.objects.hom]

@[reassoc (attr := simp)] theorem inverseIso_source :
    (inverseIso G).hom ≫ source G = target G := by
  change mapOver G.inverse ≫ mapOver G.source = mapOver G.target
  rw [← mapOver_comp, G.source_inverse]

@[reassoc (attr := simp)] theorem inverseIso_target :
    (inverseIso G).hom ≫ target G = source G := by
  change mapOver G.inverse ≫ mapOver G.target = mapOver G.source
  rw [← mapOver_comp, G.target_inverse]

theorem target_proper_of_source [IsProper (source G).hom] : IsProper (target G).hom := by
  rw [← inverseIso_source, SFT.comp_hom]
  infer_instance

end StackMHS.Descent.Groupoid

namespace StackMHS.Boundary.NCAtlas

open Descent.Groupoid

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

abbrev chartOpen : objects A.interior.groupoid ⟶ objects A.groupoid :=
  mapOver A.interiorHom.mapObjects

abbrev overlapOpen : arrows A.interior.groupoid ⟶ arrows A.groupoid :=
  mapOver A.interiorHom.mapArrows

@[reassoc] theorem overlapOpen_inverse :
    A.overlapOpen ≫ (inverseIso A.groupoid).hom =
      (inverseIso A.interior.groupoid).hom ≫ A.overlapOpen := by
  change mapOver A.interiorHom.mapArrows ≫ mapOver A.groupoid.inverse =
    mapOver A.interior.groupoid.inverse ≫ mapOver A.interiorHom.mapArrows
  rw [← mapOver_comp, ← mapOver_comp, groupoidHom_map_inverse]

theorem interior_target_square :
    IsPullback A.overlapOpen (target A.interior.groupoid) (target A.groupoid) A.chartOpen :=
  A.interior_source_square.of_iso' (inverseIso _) (inverseIso _) (Iso.refl _) (Iso.refl _)
    A.overlapOpen_inverse.symm ((inverseIso_source _).trans (Category.comp_id _).symm)
    ((inverseIso_source _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

scoped instance chartOpen_imm : IsOpenImmersion A.chartOpen.hom := A.interior_objects_open

scoped instance overlapOpen_imm : IsOpenImmersion A.overlapOpen.hom := A.interior_arrows_open

scoped instance interior_source_etale : Etale (source A.interior.groupoid).hom :=
  A.interior_etale

scoped instance interior_target_etale : Etale (target A.interior.groupoid).hom :=
  MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom A.interior_target_square) A.target_etale

variable [IsProper (source A.groupoid).hom]

scoped instance interior_source_proper : IsProper (source A.interior.groupoid).hom :=
  MorphismProperty.of_isPullback (P := @IsProper)
    (SFT.isPullback_hom A.interior_source_square) inferInstance

scoped instance interior_target_proper : IsProper (target A.interior.groupoid).hom :=
  target_proper_of_source _

end StackMHS.Boundary.NCAtlas
