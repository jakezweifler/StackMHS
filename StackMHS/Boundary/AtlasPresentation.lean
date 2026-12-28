module

public import StackMHS.Boundary.AtlasNerve
public import StackMHS.Boundary.AtlasPresentationLift
public import StackMHS.Geometry.PresentationPair

/-!
# The closed presentation of a normal crossings pair

Restrict the groupoid scheme along the closed immersion of its invariant
divisor. Its nerve is canonically isomorphic over the ambient nerve to
the simplicial closed subscheme obtained by pulling back the ideal sheaf
at every level. This identifies the arrow used in relative cohomology
with the nerve of a pair of groupoid presentations.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids
open StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

abbrev divisorObject : Over (Sp K) :=
  Over.mk (A.divisor.subschemeι ≫ A.groupoid.objects.hom)

abbrev restricting : A.divisorObject ⟶ A.groupoid.objects :=
  Over.homMk A.divisor.subschemeι rfl

/-- The full restriction of the groupoid along the invariant closed divisor. -/
abbrev restriction := AlgebraicGeometry.GroupoidScheme.restrict A.groupoid A.restricting

scoped instance divisorObjectSFT : IsSFT A.divisorObject.hom :=
  ((objects A.groupoid).closedSub A.divisor).sft

/-- The groupoid presentation of the divisor. -/
def divisorPresentation : Presentation (Sp K) := Presentation.of A.restriction.groupoid

/-- The strict arrow of presentations defining the relative theory. -/
def presentationPair : Presentation.Pair (Sp K) :=
  Arrow.mk (show A.divisorPresentation ⟶ Presentation.of A.groupoid from A.restriction.hom)

/-- The canonical map from the nerve of the closed restriction. -/
abbrev restrictedImmersion : nerve A.restriction.groupoid ⟶ A.ambient :=
  nerveMap A.restriction.hom

/-- The vertices of the restricted groupoid are the original divisor. -/
def restrictedZeroIso :
    (nerve A.restriction.groupoid) _⦋0⦌ ≅ (objects A.groupoid).closedSub A.divisor :=
  objectsIso A.restriction.groupoid ≪≫ isoOver (eqToIso A.restriction.objects_eq)

@[reassoc] theorem restrictedZeroIso_imm :
    A.restrictedZeroIso.hom ≫ (objects A.groupoid).closedImm A.divisor =
      A.restrictedImmersion.app (op ⦋0⦌) ≫ A.chart (0 : Fin 1) := by
  rw [chart_zero, restrictedImmersion, nerveMap_objects, A.restriction.mapObjects_eq,
    mapOver_comp, restrictedZeroIso, Iso.trans_hom, Category.assoc]
  rfl

/-- The vertex of the simplicial closed subscheme maps to the same divisor. -/
abbrev closedChartZero :
    A.closed _⦋0⦌ ⟶ (objects A.groupoid).closedSub A.divisor :=
  (A.chart (0 : Fin 1)).closedSub (A.ideal (op ⦋0⦌)) A.divisor le_rfl

theorem closedChartZero_square :
    IsPullback (A.immersion.app (op ⦋0⦌)) A.closedChartZero
      (A.chart (0 : Fin 1)) ((objects A.groupoid).closedImm A.divisor) :=
  (SFT.isPullback_of_hom ((A.chart (0 : Fin 1)).isPullback_closedSub A.divisor)).flip

scoped instance closedChartZero_isIso : IsIso A.closedChartZero :=
  A.closedChartZero_square.isIso_snd_of_isIso (by rw [chart_zero]; infer_instance)

scoped instance immersion_mono (i : SimplexCategoryᵒᵖ) : Mono (A.immersion.app i) :=
  inferInstanceAs (Mono ((A.ambient.obj i).closedImm (A.ideal i)))

def restrictedVertices :
    (nerve A.restriction.groupoid) _⦋0⦌ ≅ A.closed _⦋0⦌ :=
  A.restrictedZeroIso ≪≫ (asIso A.closedChartZero).symm

theorem restrictedVertices_imm :
    A.restrictedVertices.hom ≫ A.immersion.app (op ⦋0⦌) =
      A.restrictedImmersion.app (op ⦋0⦌) := by
  have : IsIso (A.chart (0 : Fin 1)) := by rw [chart_zero]; infer_instance
  rw [← cancel_mono (A.chart (0 : Fin 1)), Category.assoc, A.closedChartZero_square.w,
    restrictedVertices, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc,
    IsIso.inv_hom_id_assoc, restrictedZeroIso_imm]

/-- Full faithfulness lifts simplices from their vertices. Invariance makes
the divisor pullback cartesian over every simplicial transition, so the
vertex identification extends uniquely over the whole ambient nerve. -/
theorem existsUnique_closedIso :
    ∃! e : nerve A.restriction.groupoid ≅ A.closed, e.hom ≫ A.immersion = A.restrictedImmersion :=
  (lifts_nerveMap A.restriction.hom (restrictionFullyFaithful A.restriction)).existsUnique_iso
    A.closed_cartesian A.restrictedVertices A.restrictedVertices_imm

/-- Canonical comparison with the nerve of the closed restriction. -/
def closedIso : nerve A.restriction.groupoid ≅ A.closed :=
  A.existsUnique_closedIso.exists.choose

@[reassoc (attr := simp)] theorem closedIso_imm :
    A.closedIso.hom ≫ A.immersion = A.restrictedImmersion :=
  A.existsUnique_closedIso.exists.choose_spec

/-- The actual comparison of arrows of simplicial schemes. -/
def presentationPairIso : (Presentation.Pair.nerves (Sp K)).obj A.presentationPair ≅ A.pair :=
  Arrow.isoMk' A.restrictedImmersion A.immersion A.closedIso (Iso.refl A.ambient)
    (by rw [closedIso_imm, Iso.refl_hom, Category.comp_id])

end StackMHS.Boundary.NCAtlas
