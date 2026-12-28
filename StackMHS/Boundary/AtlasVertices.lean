module

public import StackMHS.Boundary.NormalCrossings
public import StackMHS.Betti.Point.Sub
public import StackMHS.Betti.FiniteTransferNerve
public import StackMHS.Descent.RelativeVertices
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.SmoothPullback

/-!
# Pullback of the boundary to the nerve

All operators of an étale groupoid nerve are étale. The invariant ideal
pulled back by any vertex defines the same divisor in each degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids Stacks.Divisors
open scoped Simplicial

namespace StackMHS
open Descent.RelativeVertices

namespace Descent.Groupoid

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

theorem vertex_last :
    vertex (nerve G) (1 : Fin 2) = (nerve G).δ (0 : Fin 2) := by
  unfold vertex SimplicialObject.δ
  congr 2
  ext i
  fin_cases i
  rfl

theorem vertex_first :
    vertex (nerve G) (0 : Fin 2) = (nerve G).δ (1 : Fin 2) := by
  unfold vertex SimplicialObject.δ
  congr 2
  ext i
  fin_cases i
  rfl

variable [Etale (source G).hom] [Etale (target G).hom]

theorem etale_vertex {n : ℕ} (i : Fin (n+1)) : Etale (vertex (nerve G) i).hom := by
  induction n with
  | zero =>
    have h : vertex (nerve G) i = 𝟙 _ := by
      have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := by
        ext j
        fin_cases j
        fin_cases i
        rfl
      rw [vertex, e, op_id, (nerve G).map_id]
    rw [h]
    infer_instance
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have : Etale ((nerve G).map (Segal.edge n).op).hom :=
        MorphismProperty.of_isPullback (P := @Etale) (SFT.isPullback_hom (segal G n)).flip
          (ih 0)
      have : Etale ((nerve G).δ (1 : Fin 2)).hom := by
        have : Etale (((nerve G).δ (1 : Fin 2)).hom ≫ (objectsIso G).hom.hom) := by
          rw [← SFT.comp_hom, delta_target, SFT.comp_hom]
          infer_instance
        exact Etale.of_comp _ (objectsIso G).hom.hom
      have e : vertex (nerve G) (0 : Fin (n+2)) =
          (nerve G).map (Segal.edge n).op ≫ vertex (nerve G) (0 : Fin 2) :=
        (map_vertex (nerve G) (Segal.edge n) 0).symm
      rw [e, vertex_first, SFT.comp_hom]
      infer_instance
    | succ i =>
      have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
        ⟨fun f g _ _ => Etale.etale_comp f g⟩
      have : Etale ((nerve G).map (Segal.tail n).op).hom :=
        first_face_property G (@Etale) (by intros; infer_instance) inferInstance n
      have e : vertex (nerve G) i.succ =
          (nerve G).map (Segal.tail n).op ≫ vertex (nerve G) i := (map_vertex (nerve G) (Segal.tail n) i).symm
      rw [e, SFT.comp_hom]
      have := ih i
      infer_instance

theorem etale_map {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    Etale ((nerve G).map f).hom := by
  have := etale_vertex G (0 : Fin (j.unop.len + 1))
  have : Etale (((nerve G).map f).hom ≫ (vertex (nerve G) (0 : Fin (j.unop.len + 1))).hom) := by
    rw [← SFT.comp_hom]
    exact (congrArg (fun g => Etale (SFT.Hom.hom g))
      (map_vertex (nerve G) f.unop 0)).mpr (etale_vertex G _)
  exact Etale.of_comp _ (vertex (nerve G) (0 : Fin (j.unop.len + 1))).hom

end Descent.Groupoid

namespace Boundary.NCAtlas

open Descent.Groupoid
variable {S : Scheme.{0}} (A : NCAtlas S)
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

scoped instance source_etale : Etale (source A.groupoid).hom := A.etaleSource
scoped instance target_etale : Etale (target A.groupoid).hom := A.etaleTarget

abbrev ambient := nerve A.groupoid

/-- Projection to the original chart at any chosen vertex. -/
def chart {n : ℕ} (i : Fin (n+1)) : A.ambient _⦋n⦌ ⟶ objects A.groupoid :=
  vertex A.ambient i ≫ (objectsIso A.groupoid).hom

scoped instance chart_etale {n : ℕ} (i : Fin (n+1)) : Etale (A.chart i).hom := by
  rw [chart, SFT.comp_hom]
  have := etale_vertex A.groupoid i
  infer_instance

theorem map_chart {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m+1)) :
    A.ambient.map f.op ≫ A.chart i = A.chart (f.toOrderHom i) :=
  map_vertex_assoc _ _ _ _

theorem chart_zero : A.chart (0 : Fin 1) = (objectsIso A.groupoid).hom := by
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
    ext i
    fin_cases i
    rfl
  rw [chart, vertex, e, op_id, A.ambient.map_id, Category.id_comp]

theorem chart_source : A.chart (1 : Fin 2) = (arrowsIso A.groupoid).hom ≫ source A.groupoid := by
  rw [chart, vertex_last, delta_source]

theorem chart_target : A.chart (0 : Fin 2) = (arrowsIso A.groupoid).hom ≫ target A.groupoid := by
  rw [chart, vertex_first, delta_target]

theorem comap_chart {n : ℕ} (i : Fin (n+1)) :
    A.divisor.comap (A.chart (0 : Fin (n+1))).hom = A.divisor.comap (A.chart i).hom := by
  let f := SimplexCategory.mkOfLe 0 i (Fin.zero_le _)
  have h : A.divisor.comap (A.chart (0 : Fin 2)).hom =
      A.divisor.comap (A.chart (1 : Fin 2)).hom := by
    rw [chart_target, chart_source, SFT.comp_hom, SFT.comp_hom,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact congrArg (fun D => Scheme.IdealSheafData.comap D (arrowsIso A.groupoid).hom.hom)
      A.invariant
  have q := congrArg (fun D => Scheme.IdealSheafData.comap D (A.ambient.map f.op).hom) h
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    ← SFT.comp_hom, ← SFT.comp_hom, map_chart, map_chart] at q
  exact q

abbrev ideal (i : SimplexCategoryᵒᵖ) : (A.ambient.obj i).X.IdealSheafData :=
  A.divisor.comap (A.chart (0 : Fin (i.unop.len+1))).hom

theorem comap_ideal {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    A.ideal i = (A.ideal j).comap (A.ambient.map f).hom := by
  induction i using Opposite.rec with | _ i
  induction j using Opposite.rec with | _ j
  obtain ⟨n⟩ := i
  obtain ⟨m⟩ := j
  change A.ideal (op ⦋n⦌) = (A.ideal (op ⦋m⦌)).comap (A.ambient.map f.unop.op).hom
  unfold ideal
  rw [← Scheme.IdealSheafData.comap_comp, ← SFT.comp_hom, A.map_chart f.unop]
  exact A.comap_chart _

section Field
variable {K : Type} [Field K] (B : NCAtlas (Sp K))
  [IsSFT B.groupoid.objects.hom] [IsSFT B.groupoid.arrows.hom]

theorem ideal_nc (i : SimplexCategoryᵒᵖ) : IsNormalCrossingsDivisor (B.ideal i) :=
  isNormalCrossingsDivisor_comap (B.chart (0 : Fin (i.unop.len+1))).hom B.divisor B.normalCrossings

end Field

end Boundary.NCAtlas
end StackMHS
