module

public import StackMHS.Boundary.AtlasInteriorStack

/-!
# The quotient stack of the closed restriction

Invariance of the ideal makes the source square cartesian for the
restricted groupoid. Consequently the closed restriction still has
étale source and its quotient is algebraic. Identify the pullback to
its ordinary cohomology with the restriction on the original nerves.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid
open scoped Simplicial StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

theorem restricted_cartesian {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback (A.restrictedImmersion.app i) ((nerve A.restriction.groupoid).map f)
      (A.ambient.map f) (A.restrictedImmersion.app j) := by
  refine (A.closed_cartesian f).of_iso' (A.closedIso.app i) (Iso.refl _)
    (A.closedIso.app j) (Iso.refl _) ?_ (A.closedIso.hom.naturality f).symm ?_ ?_
  · exact (congr_app A.closedIso_imm i).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (congr_app A.closedIso_imm j).trans (Category.comp_id _).symm

/-- The square of actual scheme groupoid sources is cartesian. -/
theorem restriction_source_square :
    IsPullback (mapOver A.restriction.hom.mapArrows) (source A.restriction.groupoid)
      (source A.groupoid) (mapOver A.restriction.hom.mapObjects) :=
  (A.restricted_cartesian (SimplexCategory.δ (0 : Fin 2)).op).of_iso
    (arrowsIso _) (arrowsIso _) (objectsIso _) (objectsIso _) (nerveMap_arrows _)
    (delta_source _) (delta_source _) (nerveMap_objects _)

scoped instance restriction_etale : Etale A.restriction.groupoid.source.left :=
  MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom A.restriction_source_square) A.etaleSource

variable {B : BigFppfSite.{0}} (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))

omit [IsSFT A.groupoid.arrows.hom] in
include hS in
theorem restriction_contains_objects : B.Contains A.restriction.groupoid.objects.left :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact A.restriction.groupoid.objects.hom hS

include hS in
theorem restriction_contains_arrows : B.Contains A.restriction.groupoid.arrows.left :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact A.restriction.groupoid.arrows.hom hS

local notation "hU" => A.ambient_contains_objects hS
local notation "hR" => A.ambient_contains_arrows hS
local notation "hD" => A.restriction_contains_objects hS
local notation "hT" => A.restriction_contains_arrows hS

/-- The algebraic stack quotient of the invariant closed subgroupoid. -/
def divisorStack : SFTStack.{w} B (Sp K) hS :=
  SFTStack.quotient.{w} (G := A.restriction.groupoid) hS hD hT

/-- Morphism induced by inclusion of the invariant closed subgroupoid. -/
def divisorStackMap : A.divisorStack.{w} hS ⟶ A.ambientStack.{w} hS :=
  SFTStack.quotientMap.{w} hS hD hT hU hR A.restriction.hom

def divisorCohomology : SFTStack.H s i (A.divisorStack.{w} hS) ≅
    GroupoidBetti.cohomology s i A.restriction.groupoid :=
  SFTStack.quotientCohomology.{w} (G := A.restriction.groupoid) s i hS hD hT

@[reassoc] theorem divisorCohomology_natural :
    (SFTStack.ordinary s i).map (A.divisorStackMap.{w} hS).op ≫
        (A.divisorCohomology.{w} s i hS).hom =
      (A.ambientCohomology.{w} s i hS).hom ≫ GroupoidBetti.pull s i A.restriction.hom :=
  SFTStack.quotientCohomology_natural.{w} s i hS hD hT hU hR A.restriction.hom

end StackMHS.Boundary.NCAtlas
