module

public import StackMHS.Duality.RelativeReynoldsCharts
public import StackMHS.Duality.RelativeReynoldsMatching

/-!
# Relative cohomology of the chart and overlap

The first two simplicial pairs are canonically isomorphic to the given
chart pair and its pullback along the groupoid source. The zeroth face
corresponds to source, the other face to target.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Descent.Groupoid StackMHS.Betti StackMHS.Betti.SimplicialPair
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

def chartMapIso {X Y : SchFT K} {D : X.X.IdealSheafData} {E : Y.X.IdealSheafData}
    (f : X ≅ Y) (e : D = E.comap f.hom.hom) :
    Arrow.mk (X.closedImm D) ≅ Arrow.mk (Y.closedImm E) := by
  have h : IsPullback (X.closedImm D) (chartMap f.hom e).left f.hom (Y.closedImm E) :=
    SFT.isPullback_of_hom (liftClosed_square _ _ e)
  have := h.isIso_snd_of_isIso
  exact Arrow.isoMk' _ _ (asIso (chartMap f.hom e).left) f (chartMap f.hom e).w

def chartVertexIso : levels A.pair _⦋0⦌ ≅ Arrow.mk A.chartInclusion :=
  chartMapIso (objectsIso A.groupoid) (by rw [ideal, chart_zero])

def chartEdgeIso : levels A.pair _⦋1⦌ ≅ Arrow.mk A.overlapInclusion :=
  chartMapIso (arrowsIso A.groupoid) (by
    rw [ideal, A.comap_chart (1 : Fin 2), A.chart_source, SFT.comp_hom,
      Scheme.IdealSheafData.comap_comp]
    rfl)

private theorem pair_ext {X Y : Arrow (SchFT K)} [Mono Y.hom] {u v : X ⟶ Y}
    (h : u.right = v.right) : u = v := by
  apply Arrow.hom_ext _ _ _ h
  rw [← cancel_mono Y.hom, u.w, v.w, h]

@[reassoc] theorem chartEdgeIso_source :
    (levels A.pair).δ (0 : Fin 2) ≫ A.chartVertexIso.hom = A.chartEdgeIso.hom ≫ A.chartSource := by
  have : Mono (Arrow.mk A.chartInclusion).hom := inferInstanceAs (Mono A.chartInclusion)
  apply pair_ext
  exact delta_source A.groupoid

@[reassoc] theorem chartEdgeIso_target :
    (levels A.pair).δ (1 : Fin 2) ≫ A.chartVertexIso.hom = A.chartEdgeIso.hom ≫ A.chartTarget := by
  have : Mono (Arrow.mk A.chartInclusion).hom := inferInstanceAs (Mono A.chartInclusion)
  apply pair_ext
  exact delta_target A.groupoid

theorem chart_closed_square :
    IsPullback A.chartEdgeIso.hom.left (A.closed.δ 0) A.chartSource.left
      A.chartVertexIso.hom.left := by
  change IsPullback A.chartEdgeIso.hom.left ((levels A.pair).δ (0 : Fin 2)).left
    A.chartSource.left A.chartVertexIso.hom.left
  have : IsIso A.chartVertexIso.hom.left := Arrow.leftFunc.map_isIso A.chartVertexIso.hom
  have : IsIso A.chartEdgeIso.hom.left := Arrow.leftFunc.map_isIso A.chartEdgeIso.hom
  exact IsPullback.of_horiz_isIso ⟨congrArg Arrow.Hom.left (A.chartEdgeIso_source.symm)⟩

variable (s : K →+* ℂ) (i : ℤ)

abbrev compareChart := (relativeFunctor s i).mapIso A.chartVertexIso.op

abbrev compareOverlap := (relativeFunctor s i).mapIso A.chartEdgeIso.op

/-- Pull back to the original scheme pair. -/
def chartRestriction :
    (SimplicialPair.cohomology s i).obj (op A.pair) ⟶
      (relativeFunctor s i).obj (op (Arrow.mk A.chartInclusion)) :=
  SimplicialPair.vertex s i A.pair ≫ (A.compareChart s i).inv

theorem compareChart_source :
    (A.compareChart s i).hom ≫ faceMap s i A.pair 0 =
      (relativeFunctor s i).map A.chartSource.op ≫ (A.compareOverlap s i).hom := by
  change (relativeFunctor s i).map A.chartVertexIso.hom.op ≫ (relativeFunctor s i).map _ =
    _ ≫ (relativeFunctor s i).map A.chartEdgeIso.hom.op
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, A.chartEdgeIso_source, op_comp]

theorem compareChart_target :
    (A.compareChart s i).hom ≫ faceMap s i A.pair 1 =
      (relativeFunctor s i).map A.chartTarget.op ≫ (A.compareOverlap s i).hom := by
  change (relativeFunctor s i).map A.chartVertexIso.hom.op ≫ (relativeFunctor s i).map _ =
    _ ≫ (relativeFunctor s i).map A.chartEdgeIso.hom.op
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, A.chartEdgeIso_target, op_comp]

theorem chartRestriction_condition :
    A.chartRestriction s i ≫ (relativeFunctor s i).map A.chartSource.op =
      A.chartRestriction s i ≫ (relativeFunctor s i).map A.chartTarget.op := by
  rw [← cancel_mono (A.compareOverlap s i).hom, Category.assoc, Category.assoc,
    ← compareChart_source, ← compareChart_target, chartRestriction, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  exact SimplicialPair.vertex_condition s i A.pair

theorem chartCartesian : CartesianMap A.pair := fun f => A.closed_cartesian f

end StackMHS.Boundary.NCAtlas
