module

public import StackMHS.Duality.RelativeReynoldsTransport

/-!
# Relative Reynolds operator for a normal crossings atlas

If the groupoid has proper étale source, restriction to the chart pair is
split injective. Its image is the equalizer of source and target pullbacks.
The idempotent is target pullback followed by normalized relative transfer
along the source. These statements hold in integer degrees and in mixed
Hodge structures, without choosing a trivialization of the cover.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS.Descent.Groupoid StackMHS.Betti StackMHS.Betti.FiniteTransfer
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [IsProper (source A.groupoid).hom] (s : K →+* ℂ) (i : ℤ)

/-- Normalized transfer from the overlap pair. -/
abbrev chartTransfer :
    (relativeFunctor s i).obj (op (Arrow.mk A.overlapInclusion)) ⟶
      (relativeFunctor s i).obj (op (Arrow.mk A.chartInclusion)) :=
  MHSCat.ofHom (relativeMorphism s A.chartSource_square i)

/-- Pull back by target, then average along source. -/
abbrev chartReynolds :=
  (relativeFunctor s i).map A.chartTarget.op ≫ A.chartTransfer s i

/-- Formula on the underlying rational singular cohomology groups. -/
theorem chartReynolds_apply (x : (relativeFunctor s i).obj (op (Arrow.mk A.chartInclusion))) :
    MHSCat.hom (A.chartReynolds s i) x =
      relativeH (Sp.pt s) A.chartSource_square i
        (pullPairH (Sp.pt s) A.chartTarget_square.w i x) := rfl

theorem compareOverlap_transfer :
    (A.compareOverlap s i).hom ≫
        SimplicialPair.relTransfer s i A.chartCartesian (cartesian_nerve A.groupoid) 0 =
      A.chartTransfer s i ≫ (A.compareChart s i).hom := by
  have : IsProper (A.pair.right.δ (0 : Fin 2)).hom := (cartesian_nerve A.groupoid).proper 0
  have : Etale (A.pair.right.δ (0 : Fin 2)).hom := (cartesian_nerve A.groupoid).etale 0
  have h : IsPullback (arrowsIso A.groupoid).hom (A.ambient.δ (0 : Fin 2))
      (source A.groupoid) (objectsIso A.groupoid).hom :=
    IsPullback.of_horiz_isIso ⟨(delta_source A.groupoid).symm⟩
  exact relativeMorphism_baseChange s A.chartSource_square i
    (SimplicialPair.face_square A.chartCartesian (0 : Fin 2))
    A.chartEdgeIso.hom.w A.chartVertexIso.hom.w h A.chart_closed_square

theorem compareChart_reynolds :
    (A.compareChart s i).hom ≫
        SimplicialPair.relProjector s i A.chartCartesian (cartesian_nerve A.groupoid) =
      A.chartReynolds s i ≫ (A.compareChart s i).hom := by
  change (A.compareChart s i).hom ≫ SimplicialPair.faceMap s i A.pair 1 ≫
    SimplicialPair.relTransfer s i A.chartCartesian (cartesian_nerve A.groupoid) 0 = _
  rw [← Category.assoc, compareChart_target, Category.assoc, compareOverlap_transfer,
    chartReynolds, Category.assoc]

/-- Average and descend to the cohomology of the relative nerve. -/
def chartRetraction :
    (relativeFunctor s i).obj (op (Arrow.mk A.chartInclusion)) ⟶
      (SimplicialPair.cohomology s i).obj (op A.pair) :=
  (A.compareChart s i).hom ≫ SimplicialPair.vertexRetraction s i
    A.chartCartesian (cartesian_nerve A.groupoid)

@[reassoc (attr := simp)] theorem chartRestriction_retraction :
    A.chartRestriction s i ≫ A.chartRetraction s i = 𝟙 _ := by
  rw [chartRestriction, chartRetraction, Category.assoc, Iso.inv_hom_id_assoc,
    SimplicialPair.vertex_vertexRetraction]

@[reassoc] theorem chartRetraction_restriction :
    A.chartRetraction s i ≫ A.chartRestriction s i = A.chartReynolds s i := by
  rw [← cancel_mono (A.compareChart s i).hom, chartRestriction,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, chartRetraction,
    Category.assoc, SimplicialPair.vertexRetraction_vertex, compareChart_reynolds]

@[reassoc (attr := simp)] theorem chartReynolds_idempotent :
    A.chartReynolds s i ≫ A.chartReynolds s i = A.chartReynolds s i := by
  rw [← chartRetraction_restriction, Category.assoc, chartRestriction_retraction_assoc]

@[reassoc (attr := simp)] theorem chartRestriction_reynolds :
    A.chartRestriction s i ≫ A.chartReynolds s i = A.chartRestriction s i := by
  rw [← chartRetraction_restriction, chartRestriction_retraction_assoc]

theorem chartRestriction_mono : Mono (A.chartRestriction s i) :=
  mono_of_mono_fac (A.chartRestriction_retraction s i)

theorem chartRestriction_injective :
    Function.Injective (MHSCat.hom (A.chartRestriction s i)).toLinearMap :=
  (MHSCat.mono_iff_injective _).mp (A.chartRestriction_mono s i)

theorem chartRestriction_range :
    LinearMap.range (MHSCat.hom (A.chartRestriction s i)).toLinearMap =
      LinearMap.range (MHSCat.hom (A.chartReynolds s i)).toLinearMap := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, congrArg (fun f => MHSCat.hom f x) (A.chartRestriction_reynolds s i)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, congrArg (fun f => MHSCat.hom f x) (A.chartRetraction_restriction s i)⟩

theorem chartTransfer_pull :
    (relativeFunctor s i).map A.chartSource.op ≫ A.chartTransfer s i = 𝟙 _ := by
  have : Surjective (source A.groupoid).hom := by
    constructor
    intro x
    refine ⟨A.groupoid.identity.left x, ?_⟩
    exact congrArg (fun f : A.groupoid.objects ⟶ A.groupoid.objects => f.left x) A.groupoid.source_identity
  exact relativeMorphism_pull s A.chartSource_square i

/-- Restriction realizes the equalizer of the two maps in MHSCat. -/
def chartRestriction_isLimit : IsLimit (Fork.ofι (A.chartRestriction s i)
    (A.chartRestriction_condition s i)) :=
  Fork.IsLimit.mk _
    (fun T => T.ι ≫ A.chartRetraction s i)
    (fun T => by
      change (T.ι ≫ A.chartRetraction s i) ≫ A.chartRestriction s i = T.ι
      rw [Category.assoc, chartRetraction_restriction, chartReynolds, ← Category.assoc,
        ← T.condition, Category.assoc, chartTransfer_pull, Category.comp_id])
    (fun T m hm => by
      change m ≫ A.chartRestriction s i = T.ι at hm
      rw [← hm, Category.assoc, chartRestriction_retraction]
      exact (Category.comp_id m).symm)

end StackMHS.Boundary.NCAtlas
