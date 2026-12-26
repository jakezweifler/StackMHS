/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Kahler/LogPurityProof.lean.
The last two lemmas adapt the private support_iff and chart proofs. We use
the partial coordinate chart directly and retain just its open image,
without the logarithmic generators or residue data.
-/
module

public import StackMHS.Hodge.Deligne.SnPair
public import StackMHS.Betti.An.SFT
import StackMHS.Betti.An.Smooth
import StackMHS.Geometry.Smooth.SNCBasic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Connected punctured neighborhoods of a normal crossings boundary

For j : U → X from an SNC pair, every complex point of X has arbitrarily
small open neighborhoods with connected and nonempty inverse image.
In suitable coordinates the inverse image is a product of punctured
complex disks and a ball. This applies also on a crossing of several
components and on the open part itself.
-/

@[expose] public noncomputable section

open TopologicalSpace Topology Metric Set Filter AlgebraicGeometry
open OAI.NumberTheory.Transcendence

namespace StackMHS.Geometry

/-- A punctured disk is the image of the product of an interval and
the unit circle. -/
theorem isConnected_puncturedDisk {r : ℝ} (hr : 0 < r) :
    IsConnected (ball (0 : ℂ) r \ {0}) := by
  have h := (isConnected_Ioo hr).prod (isConnected_sphere
    (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num) 0
    (show (0 : ℝ) ≤ 1 by norm_num))
  have hc := h.image (fun p => p.1 • p.2)
    (continuous_fst.smul continuous_snd).continuousOn
  convert hc using 1
  ext z
  constructor
  · rintro ⟨hz, hz0⟩
    have hn := norm_pos_iff.mpr (show z ≠ 0 from hz0)
    refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨hn,by simpa using hz⟩, ?_⟩, smul_inv_smul₀ hn.ne' z⟩
    rw [mem_sphere_zero_iff_norm]
    simp [hn.ne']
  · rintro ⟨⟨a,b⟩, ⟨⟨ha,h⟩, hb⟩, rfl⟩
    have hb' : ‖b‖ = 1 := mem_sphere_zero_iff_norm.mp hb
    have e : ‖a • b‖ = a := by rw [norm_smul, hb', Real.norm_eq_abs, abs_of_pos ha, mul_one]
    exact ⟨by simpa only [mem_ball, dist_zero_right, e] using h,
      norm_pos_iff.mp (e.symm ▸ ha)⟩

private theorem isConnected_puncturedProduct {I E : Type} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : (I → ℂ) × E)
    (hv : ∀ i, v.1 i = 0) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball v r ∩ {y | ∀ i, y.1 i ≠ 0}) := by
  have h : IsConnected (Set.pi (univ : Set I) (fun _ => ball (0 : ℂ) r \ {0})) :=
    isConnected_univ_pi.mpr fun _ => isConnected_puncturedDisk hr
  convert h.prod (isConnected_ball (x := v.2) hr) using 1
  rw [← ball_prod_same v.1 v.2 r, ball_pi _ hr]
  ext p
  simp only [mem_inter_iff, mem_prod, Set.mem_pi, mem_univ, forall_const, mem_ofPred_eq,
    Set.mem_sdiff, mem_singleton_iff, hv]
  grind

/-- Connected preimages on a neighborhood basis, in a local complement
of coordinate hyperplanes. -/
theorem connected_preimages_of_chart {Y X I E : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : Y → X} (hj : IsEmbedding j) {x : X}
    (e : OpenPartialHomeomorph X ((I → ℂ) × E)) (hx : x ∈ e.source)
    (h0 : ∀ i, (e x).1 i = 0)
    (hr : ∀ᶠ z in 𝓝 x, z ∈ Set.range j ↔ ∀ i, (e z).1 i ≠ 0)
    (U : Opens X) (hu : x ∈ U) :
    ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ IsConnected (j ⁻¹' V) := by
  have he := e.map_source hx
  have hn := (e.continuousAt_symm he).tendsto
  rw [e.left_inv hx] at hn
  obtain ⟨r, hpos, hr'⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds he) (hn (inter_mem (U.isOpen.mem_nhds hu) hr)))
  let V : Opens X := ⟨e.symm '' ball (e x) r, e.symm.isOpen_image_of_subset_source
    isOpen_ball (fun _ h => (hr' h).1)⟩
  refine ⟨V, ⟨e x, mem_ball_self hpos, e.left_inv hx⟩, ?_, ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (hr' hv).2.1
  · have hc : IsConnected (j '' (j ⁻¹' V)) := by
      rw [image_preimage_eq_inter_range]
      convert (isConnected_puncturedProduct _ h0 hpos).image e.symm
        (e.continuousOn_symm.mono fun _ h => (hr' h.1).1) using 1
      ext y
      constructor
      · rintro ⟨⟨v,hv,rfl⟩,hy⟩
        have h := (hr' hv).2.2.mp hy
        rw [e.right_inv (hr' hv).1] at h
        exact ⟨v,⟨hv,h⟩,rfl⟩
      · rintro ⟨v,⟨hv,h⟩,rfl⟩
        refine ⟨⟨v,hv,rfl⟩,(hr' hv).2.2.mpr ?_⟩
        rw [e.right_inv (hr' hv).1]
        exact h
    exact ⟨hc.nonempty.of_image, hj.isInducing.isPreconnected_image.mp hc.isPreconnected⟩

private theorem support_iff {T : Scheme.{0}} (I : T.IdealSheafData) (p : T.pt ℂ) (z : T.Raw)
    (h : I.stalk p.support = Ideal.span {z p.support}) :
    p.support ∉ I.support ↔ p.eval z ≠ 0 := by
  rw [I.mem_support_iff_stalk_ne_top,h,not_ne_iff,Ideal.span_singleton_eq_top]
  exact (isUnit_map_iff p.evalOs _).symm.trans isUnit_iff_ne_zero

/-- Analytic SNC coordinates give a basis with connected inverse images. -/
theorem snc_connected_preimages {K : Type} [Field K] (B : SNC K) (s : (Sp K).pt ℂ)
    (x : B.bar.pt s) (U : Opens (B.bar.pt s)) (hu : x ∈ U) :
    ∃ V : Opens (B.bar.pt s), x ∈ V ∧ V ≤ U ∧ IsConnected (B.j.pt (s := s) ⁻¹' (V : Set _)) := by
  obtain ⟨z,hz⟩ := (B.snc.sncAt x.val.support).exists_raw
  obtain ⟨hc,hx,_⟩ := hz.self_of_nhds
  have := hc.finite
  let := Fintype.ofFinite (Scheme.Hom.active x.val.support B.D)
  obtain ⟨n,e,he,eq⟩ := hc.exists_anChart (x := x) z (fun i => (hx i).1)
  apply connected_preimages_of_chart (B.j.isEmbedding_pt s) e.toOpenPartialHomeomorph
    he _ _ U hu
  · intro i
    rw [Analytic.RegChart.coe_toOpenPartialHomeomorph, eq]
    exact not_ne_iff.mp (mt (support_iff _ _ _ (hx i).2).mpr (not_not_intro i.property))
  · refine ((B.bar.π.anSupport s).continuous.continuousAt.eventually hz).mono ?_
    rintro y ⟨_,hy,hy'⟩
    simp only [Analytic.RegChart.coe_toOpenPartialHomeomorph, eq]
    refine ((B.j.mem_range_analytic_pt y).trans (B.range _)).trans ?_
    constructor
    · exact fun h i => (support_iff _ _ _ (hy i).2).mp (h i)
    · intro h i hi
      let k : Scheme.Hom.active x.val.support B.D := ⟨i, hy' i hi⟩
      exact (support_iff _ _ _ (hy k).2).mpr (h k) hi

end StackMHS.Geometry
