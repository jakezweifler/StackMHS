module

public import StackMHS.Weights.ProjectiveChart
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Connected complements in complex charts

A subset of a convex open set containing the nonvanishing locus of a
nonzero holomorphic function is connected. The argument uses the
isolated zeros theorem on complex lines, including when a point added
back to the nonvanishing locus lies on the zero set.
-/

@[expose] public noncomputable section

open Topology Filter Metric Set

namespace StackMHS.Betti

/-- Connected intersections with arbitrarily small neighborhoods give
connected intersections with arbitrary connected open sets. -/
theorem isConnected_inter_of_basis {X : Type*} [TopologicalSpace X] {B A : Set X}
    (hb : IsConnected B) (ho : IsOpen B)
    (hl : ∀ x ∈ B, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V ∩ A)) :
    IsConnected (B ∩ A) := by
  have hd : B ⊆ closure (B ∩ A) := by
    intro x hx
    apply mem_closure_iff_nhds.mpr
    intro U hu
    obtain ⟨V, _, hv, ⟨y, hy, hya⟩, _⟩ := hl x hx (U ∩ B) (inter_mem hu (ho.mem_nhds hx))
    exact ⟨y, (hv hy).1, (hv hy).2, hya⟩
  obtain ⟨x,hx⟩ := hb.nonempty
  refine ⟨?_, ?_⟩
  · obtain ⟨_, _, hv, ⟨y, hy, hya⟩, _⟩ := hl x hx B (ho.mem_nhds hx)
    exact ⟨y, hv hy, hya⟩
  · rintro U W hu hw hcov ⟨u, hus, huu⟩ ⟨w, hws, hww⟩
    have hc : B ⊆ closure (B ∩ A ∩ U) ∪ closure (B ∩ A ∩ W) := by
      rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left hcov]
      exact hd
    obtain ⟨y, hy, hU, hW⟩ := isPreconnected_closed_iff.mp hb.isPreconnected _ _
      isClosed_closure isClosed_closure hc ⟨u, hus.1, subset_closure ⟨hus, huu⟩⟩
      ⟨w, hws.1, subset_closure ⟨hws, hww⟩⟩
    obtain ⟨V, hV, hv, hv'⟩ := hl y hy B (ho.mem_nhds hy)
    obtain ⟨a, ha, ha', haU⟩ := mem_closure_iff_nhds.mp hU V hV
    obtain ⟨b, hb, hb', hbW⟩ := mem_closure_iff_nhds.mp hW V hV
    have sub : V ∩ A ⊆ B ∩ A := fun _ h => ⟨hv h.1, h.2⟩
    obtain ⟨c, hc, hc'⟩ := hv'.isPreconnected U W hu hw (sub.trans hcov)
      ⟨a, ⟨ha, ha'.2⟩, haU⟩ ⟨b, ⟨hb, hb'.2⟩, hbW⟩
    exact ⟨c, sub hc, hc'⟩

private theorem isConnected_punctured_ball (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsConnected (ball x r \ {x}) := by
  convert (Geometry.isConnected_puncturedDisk hr).image (fun z => z + x)
    (continuous_id.add continuous_const).continuousOn using 1
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    exact ⟨z - x, ⟨by simpa [mem_ball, dist_eq_norm] using hz,
      sub_ne_zero.mpr (show z ≠ x from hz')⟩, sub_add_cancel z x⟩
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    exact ⟨by simpa [mem_ball, dist_eq_norm] using hw, by simpa using hw'⟩

private theorem isConnected_inter_line {B A : Set ℂ} (hb : IsConnected B) (ho : IsOpen B)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f B) {z : ℂ} (hz : z ∈ B) (hn : f z ≠ 0)
    (hA : ∀ x ∈ B, f x ≠ 0 → x ∈ A) : IsConnected (B ∩ A) := by
  apply isConnected_inter_of_basis hb ho
  intro x hx U hu
  have h : ∀ᶠ y in 𝓝[≠] x, f y ≠ 0 := by
    by_contra! h'
    exact hn ((hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hb.isPreconnected hx h') hz)
  obtain ⟨r, hr, hv⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hu (inter_mem (ho.mem_nhds hx) (eventually_nhdsWithin_iff.mp h)))
  refine ⟨ball x r, ball_mem_nhds x hr, fun _ hy => (hv hy).1, ?_⟩
  have hsub : ball x r \ {x} ⊆ A :=
    fun y hy => hA y (hv hy.1).2.1 ((hv hy.1).2.2 hy.2)
  by_cases hx' : x ∈ A
  · have hall : ball x r ⊆ A := by
      intro y hy
      by_cases hxy : y = x
      · exact hxy.symm ▸ hx'
      · exact hsub ⟨hy, hxy⟩
    rw [inter_eq_self_of_subset_left hall]
    exact isConnected_ball hr
  · have he : ball x r ∩ A = ball x r \ {x} :=
      Set.Subset.antisymm (fun _ h => ⟨h.1, fun e => hx' (e ▸ h.2)⟩)
        (fun _ h => ⟨h.1, hsub h⟩)
    rw [he]
    exact isConnected_punctured_ball x hr

/-- Lines through one nonzero point suffice, even for a function of many variables. -/
theorem isConnected_inter_of_analytic {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {B A : Set E} (hb : Convex ℝ B) (ho : IsOpen B)
    {f : E → ℂ} (hf : AnalyticOnNhd ℂ f B) {z : E} (hz : z ∈ B) (hn : f z ≠ 0)
    (hA : ∀ x ∈ B, f x ≠ 0 → x ∈ A) : IsConnected (B ∩ A) := by
  refine ⟨⟨z, hz, hA z hz hn⟩, isPreconnected_of_forall z ?_⟩
  intro y hy
  let L (t : ℂ) := t • (y - z) + z
  have hL (t : ℂ) : AnalyticAt ℂ L t :=
    (analyticAt_id.smul analyticAt_const).add analyticAt_const
  have cL : Continuous L := continuous_iff_continuousAt.mpr fun t => (hL t).continuousAt
  have h0 : L 0 = z := by simp [L]
  have h1 : L 1 = y := by simp [L]
  have hB : Convex ℝ (L ⁻¹' B) := by
    intro a ha b hb' u v hu hv huv
    have e : L (u • a + v • b) = u • L a + v • L b := by
      simp only [L, add_smul, smul_assoc, smul_add]
      rw [add_add_add_comm, ← add_smul, huv, one_smul]
    rw [mem_preimage, e]
    exact hb ha hb' hu hv huv
  have h0' : (0 : ℂ) ∈ L ⁻¹' B := by rwa [mem_preimage, h0]
  have h1' : (1 : ℂ) ∈ L ⁻¹' (B ∩ A) := by rwa [mem_preimage, h1]
  have hc := isConnected_inter_line (A := L ⁻¹' A) ⟨⟨_, h0'⟩, hB.isPreconnected⟩ (ho.preimage cL)
    (hf.comp (fun t _ => hL t) (mapsTo_preimage L B)) h0'
    (by simpa [h0] using hn) (fun t ht => hA _ ht)
  refine ⟨_, image_preimage_subset L (B ∩ A), ⟨0, ?_, h0⟩, ⟨1, h1', h1⟩,
    hc.isPreconnected.image L cL.continuousOn⟩
  rw [mem_preimage, h0]
  exact ⟨hz, hA z hz hn⟩

end StackMHS.Betti
