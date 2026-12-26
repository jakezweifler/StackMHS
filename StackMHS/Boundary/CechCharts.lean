module

public import StackMHS.Boundary.Intersections
public import StackMHS.Weights.ConvergenceCechPower

/-!
# Intersections as charts on Čech powers

Fixing the summand of each projection from a Čech power defines an open
subscheme. Its universal property identifies it with the wide pullback of
the indicated components. This proves smoothness of every Čech power from
the smoothness of intersections of distinct components.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open StackMHS.Descent.CechBaseChange
open scoped Simplicial

namespace StackMHS.Boundary.ClosedFamily

variable {S : Scheme.{0}} {Z : SFT S} {ι : Type} [Finite ι] (D : ClosedFamily Z ι)
  (n : ℕ) (t : Fin (n + 1) → ι)

/-- The locus on which each coordinate lies in the chosen summand. -/
def chart : (D.level n).X.Opens :=
  ⟨⋂ i, (D.coord n i).hom ⁻¹' Set.range (D.summand (t i)).hom,
    isOpen_iInter_of_finite (fun i =>
      (D.summand (t i)).hom.isOpenEmbedding.isOpen_range.preimage (D.coord n i).hom.continuous)⟩

theorem mem_chart (x : (D.level n).X) : x ∈ D.chart n t ↔
    ∀ i, (D.coord n i).hom x ∈ Set.range (D.summand (t i)).hom :=
  Set.mem_iInter

theorem charts_cover : iSup (D.chart n) = ⊤ := by
  apply top_unique
  intro x _
  have h (i : Fin (n + 1)) := D.summand_cover ((D.coord n i).hom x)
  exact TopologicalSpace.Opens.mem_iSup.mpr
    ⟨fun i => (h i).choose, (D.mem_chart n _ x).mpr fun i => (h i).choose_spec⟩

section Charts

variable [IsLocallyNoetherian S]

abbrev chartObj := (D.level n).openSub (D.chart n t)

abbrev chartIn : D.chartObj n t ⟶ D.level n := (D.level n).openImm (D.chart n t)

/-- On a chart each coordinate factors through the chosen summand. -/
theorem chart_factor (i : Fin (n + 1)) :
    ∃ f : D.chartObj n t ⟶ D.piece (t i), f ≫ D.summand (t i) = D.chartIn n t ≫ D.coord n i := by
  let p := D.chartIn n t ≫ D.coord n i
  let u := D.summand (t i)
  have hr : Set.range p.hom ⊆ Set.range u.hom := by
    rintro _ ⟨x, rfl⟩
    exact (D.mem_chart n t _).mp x.property i
  let f := IsOpenImmersion.lift u.hom p.hom hr
  have hf : f ≫ u.hom = p.hom := IsOpenImmersion.lift_fac ..
  refine ⟨⟨f, ?_⟩, SFT.Hom.ext hf⟩
  rw [← u.over, ← Category.assoc, hf, p.over]

/-- Restriction from the chart to the intersection. -/
def fromChart : D.chartObj n t ⟶ D.stratum t :=
  D.liftStratum t (D.chartIn n t ≫ D.levelBase n)
    (fun i => (D.chart_factor n t i).choose) (fun i => by
      rw [← D.summand_arrow (t i), ← Category.assoc, (D.chart_factor n t i).choose_spec,
        Category.assoc, D.coord_comp])

@[reassoc] theorem fromChart_toLevel :
    D.fromChart n t ≫ D.toLevel n t = D.chartIn n t := by
  apply hom_ext D.arrow.hom (op ⦋n⦌)
  · change _ ≫ D.levelBase n = _ ≫ D.levelBase n
    rw [Category.assoc, D.toLevel_base, fromChart, D.liftStratum_base]
  · intro i
    change _ ≫ D.coord n i = _ ≫ D.coord n i
    rw [Category.assoc, D.toLevel_coord, fromChart, ← Category.assoc, D.liftStratum_proj]
    exact (D.chart_factor n t i).choose_spec

/-- The map of the ordered intersection factors through its chart. -/
def toChart : D.stratum t ⟶ D.chartObj n t :=
  (D.toLevel n t).openLift (D.chart n t) (by
    intro x _
    apply (D.mem_chart n t _).mpr
    intro i
    refine ⟨(D.stratumProj t i).hom x, ?_⟩
    change (D.stratumProj t i ≫ D.summand (t i)).hom x =
      (D.toLevel n t ≫ D.coord n i).hom x
    rw [D.toLevel_coord])

@[simp, reassoc] theorem toChart_in :
    D.toChart n t ≫ D.chartIn n t = D.toLevel n t := SFT.Hom.openLift_imm ..

/-- The geometric chart of a tuple is its scheme-theoretic intersection. -/
def chartIso : D.chartObj n t ≅ D.stratum t where
  hom := D.fromChart n t
  inv := D.toChart n t
  hom_inv_id := by
    rw [← cancel_mono (D.chartIn n t), Category.assoc, D.toChart_in, D.fromChart_toLevel,
      Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (D.toLevel n t), Category.assoc, D.fromChart_toLevel, D.toChart_in,
      Category.id_comp]

instance toLevel_open : IsOpenImmersion (D.toLevel n t).hom := by
  rw [← D.toChart_in, SFT.comp_hom]
  have : IsIso (D.toChart n t).hom := inferInstanceAs (IsIso (D.chartIso n t).inv.hom)
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
/-- The geometry of distinct intersections suffices also for tuples with repeated indices. -/
theorem smooth_level (h : D.SmoothIntersections) : Smooth (D.level n).π := by
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) (D.chart n) (D.charts_cover n)
  intro t
  have := D.smooth_stratum h t
  change Smooth (D.chartObj n t).π
  rw [← (D.chartIso n t).hom.over]
  infer_instance

end Charts

/-- Quasi-projectivity of the pieces is inherited by every Čech power. -/
theorem quasiProjective_level [∀ k, IsQuasiProjective (D.piece k).π] :
    IsQuasiProjective (D.level n).π := by
  have : IsQuasiProjective D.arrow.left.π := SFTSum.quasiProjective D.piece
  exact Weights.CechPower.quasiProjective D.arrow.hom n

/-- The analogous statement for projective pieces. -/
theorem projective_level [∀ k, IsProjective (D.piece k).π] :
    IsProjective (D.level n).π := by
  have : IsProjective D.arrow.left.π := SFTSum.projective D.piece
  exact Weights.CechPower.projective D.arrow.hom n

end StackMHS.Boundary.ClosedFamily
