module

public import StackMHS.Boundary.AtlasNerve
public import StackMHS.Boundary.OrderedCech
public import StackMHS.Boundary.OrderedSFT

/-!
# Geometry of the normalization resolution

The nonempty Čech levels are the corresponding fibre powers over the
ambient chart. In particular they are smooth even on partial diagonals.
The atlas direction inherits the face pullbacks of the original nerve.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Divisors
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas
open Ordered Descent.Groupoid

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

abbrev branchAt (i : SimplexCategoryᵒᵖ) := normalizationToAmbient (A.ideal i)

/-- The family of ordered distinct strata on each atlas simplex. -/
abbrev strata (i : SimplexCategoryᵒᵖ) : SFTBranches (Sp K) :=
  divisorDiagram (A.ambient.obj i) (A.ideal i) (A.ideal_nc i)

/-- Repetitions allowed, so every simplex operator is defined. -/
def powerIso (p i : SimplexCategoryᵒᵖ) :
    ((A.resolution.obj p).obj i).X ≅ fibrePower (A.branchAt i) (p.unop.len+1) :=
  cechPowerIso (A.normalizationAt i).hom (A.ideal i).subschemeι p

@[reassoc] theorem powerIso_proj (p i : SimplexCategoryᵒᵖ) :
    (A.powerIso p i).hom ≫ fibrePowerProj (A.branchAt i) (p.unop.len+1) =
      ((A.toAmbient p).app i).hom :=
  cechPowerIso_proj (A.normalizationAt i).hom (A.ideal i).subschemeι p

@[reassoc] theorem powerIso_map {p q : SimplexCategoryᵒᵖ} (f : p ⟶ q)
    (i : SimplexCategoryᵒᵖ) :
    ((A.resolution.map f).app i).hom ≫ (A.powerIso q i).hom =
      (A.powerIso p i).hom ≫ powerMap (A.branchAt i) f.unop.toOrderHom :=
  cechPowerIso_map (A.normalizationAt i).hom (A.ideal i).subschemeι f

theorem transitionSquare {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback (A.branchAt i) (A.transition f).left.hom (A.ambient.map f).hom
      (A.branchAt j) :=
  liftBranch_square _ _ (A.comap_ideal f)

@[reassoc] theorem powerIso_chart (p : SimplexCategoryᵒᵖ)
    {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    ((A.resolution.obj p).map f).hom ≫ (A.powerIso p j).hom =
      (A.powerIso p i).hom ≫ fibrePowerBaseChangeMap (A.transitionSquare f) (p.unop.len+1) :=
  cechPowerIso_baseChange (p := (A.normalizationAt i).hom)
    (p' := (A.normalizationAt j).hom) (j := (A.ideal i).subschemeι)
    (j' := (A.ideal j).subschemeι) (A.transition f) (A.transitionSquare f) p

theorem finite_toAmbient (p i : SimplexCategoryᵒᵖ) : IsFinite ((A.toAmbient p).app i).hom := by
  rw [← powerIso_proj]
  have := (NCStrata.normalization (A.ideal i) (A.ideal_nc i)).1
  have : IsFinite (A.branchAt i) := inferInstanceAs
    (IsFinite (divisorNormalization (A.ideal i) ≫ (A.ideal i).subschemeι))
  have := NCStrata.finite_fibrePowerProj (A.branchAt i) (p.unop.len+1)
  infer_instance

theorem smooth_resolution [PerfectField K] (p i : SimplexCategoryᵒᵖ) :
    Smooth ((A.resolution.obj p).obj i).π := by
  have : Smooth (fibrePowerProj (A.branchAt i) (p.unop.len+1) ≫ (A.ambient.obj i).π) :=
    NCStrata.smoothAmbientPower _ _ (A.ideal_nc i) p.unop.len
  rw [← ((A.toAmbient p).app i).over, ← powerIso_proj, Category.assoc]
  infer_instance

theorem etale_resolution (p : SimplexCategoryᵒᵖ) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    Etale ((A.resolution.obj p).map f).hom :=
  MorphismProperty.of_isPullback (P := @Etale)
    (SFT.isPullback_hom (A.toAmbient_cartesian p f)) (A.ambient_etale f)

/-- The squares needed by finite étale transfer, before shrinking the base. -/
theorem resolution_faces (p : SimplexCategoryᵒᵖ) {n : ℕ} (i : Fin (n+2)) :
    IsPullback ((A.resolution.obj p).δ i.succ) ((A.resolution.obj p).δ 0)
      ((A.resolution.obj p).δ 0) ((A.resolution.obj p).δ i) := by
  refine IsPullback.of_right ?_ ((A.resolution.obj p).δ_comp_δ (Fin.zero_le i))
    (A.toAmbient_cartesian p (SimplexCategory.δ (0 : Fin (n+2))).op)
  unfold SimplicialObject.δ
  rw [(A.toAmbient p).naturality, (A.toAmbient p).naturality]
  exact (A.toAmbient_cartesian p _).paste_horiz (face_square A.groupoid i)

end StackMHS.Boundary.NCAtlas
