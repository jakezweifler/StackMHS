module

public import StackMHS.Betti.DensePunctured
public import StackMHS.Betti.An.SFT
public import StackMHS.Betti.An.Eval
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StackMHS.Betti.An.StalkFlat
import StackMHS.Betti.An.Smooth
import StackMHS.Geometry.Ideal.FG
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Dense opens of smooth schemes on complex points

For a dense Zariski open of a smooth scheme locally of finite type over a
subfield of ℂ, the vanishing ideal of its complement has nonzero stalks.
Faithful flatness and smoothness give a holomorphic germ that does not vanish
identically and vanishes on the complement. Balls in complex manifold
charts then give a neighborhood basis meeting the open in connected sets.
-/

@[expose] public noncomputable section

open TopologicalSpace Topology Metric Set Filter AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Analytic

namespace StackMHS.Betti

private theorem nonzero_stalk_of_dense {X : Scheme.{0}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hd : Dense (I.support : Set X)ᶜ) (x : X) : I.stalk x ≠ ⊥ := by
  intro h
  have e : I.stalk x = (⊥ : X.IdealSheafData).stalk x := by simpa using h
  obtain ⟨y, hy, he⟩ := ((mem_closure_iff_frequently.mp (hd x)).and_eventually
    (I.fg.eventually_stalk_eq (⊥ : X.IdealSheafData).fg e)).exists
  apply hy
  exact I.mem_support_iff_stalk_ne_top.mpr (by rw [he, Scheme.IdealSheafData.stalk_bot]; exact bot_ne_top)

variable {K : Type} [Field K] {X : Scheme.{0}} (π : X ⟶ Sp K) [Smooth π]
    (s : (Sp K).pt ℂ)

open Scheme.IdealSheafData in
private theorem dense_germ {D : Set X} (ho : IsOpen D) (hd : Dense D) (x : π.An s) :
    ∃ f : π.An s → ℂ, HolAt f x ∧ (∃ᶠ y in 𝓝 x, f y ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 → y.val.support ∈ D := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  let I := vanishingIdeal (⟨Dᶜ, ho.isClosed_compl⟩ : Closeds X)
  have hI : (I.support : Set X) = Dᶜ := coe_support_vanishingIdeal _
  obtain ⟨a, ha, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (nonzero_stalk_of_dense I (by rwa [hI, compl_compl]) x.val.support)
  obtain ⟨u, hu, rfl⟩ := X.exists_regAt a
  refine ⟨fun y => y.val.eval u, π.regAt_eval hu, ?_, ?_⟩
  · intro h
    have e : (fun y : π.An s => y.val.eval u) =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
      h.mono fun _ hn' => not_ne_iff.mp hn'
    apply hn
    apply π.injective_anOs x
    apply (π.bijective_anHolOs x).injective
    rw [map_zero, map_zero]
    exact (π.anHolOs_anRaw (x := x) hu).trans
      ((holGerm_congr e).trans (by simp))
  · filter_upwards [(π.anSupport s).continuous.continuousAt.eventually
      (I.eventually_mem_stalk hu ha)] with y hy hne
    have h : y.val.support ∉ I.support := fun h' =>
      (I.mem_support_iff_stalk_le.mp h' hy) ((isUnit_map_iff y.val.evalOs _).mp
        (isUnit_iff_ne_zero.mpr hne))
    change y.val.support ∉ (I.support : Set X) at h
    rwa [hI, mem_compl_iff, not_not] at h

private theorem chart_ball {A : Type} [TopologicalSpace A] [Plots A]
    {n : ℕ} (e : Chart A (Cn n)) {x : A} (hx : x ∈ e.source)
    {U : Set A} (hu : U ∈ 𝓝 x) :
    ∃ r : ℝ, 0 < r ∧ ball (e x) r ⊆ e.target ∩ e.symm ⁻¹' U ∧
      e.symm '' ball (e x) r ∈ 𝓝 x := by
  have he := e.map_source hx
  have ht := (e.symm.continuousAt he).tendsto
  rw [e.left_inv hx] at ht
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.open_target.mem_nhds he) (ht hu))
  refine ⟨r, hr, h, ?_⟩
  filter_upwards [e.eventually_left_inv hx, (e.continuousAt hx) (ball_mem_nhds _ hr)]
    with y hy hy'
  exact ⟨e y, hy', hy⟩

/-- Local path connectedness of the complex points of a smooth scheme. -/
theorem locallyPathConnected_smooth : LocallyPathConnectedSpace (π.An s) where
  path_connected_basis x := by
    rw [hasBasis_self]
    intro U hU
    obtain ⟨e, he⟩ := (π.smoothAt _).exists_anChart (x := x)
    obtain ⟨r, hr, h, hb⟩ := chart_ball e he hU
    refine ⟨_, hb, (isPathConnected_ball hr).image' ?_, ?_⟩
    · exact e.regOn_symm.continuousOn.mono (fun _ hy => (h hy).1)
    · rintro _ ⟨y, hy, rfl⟩
      exact (h hy).2

/-- Arbitrarily small analytic neighborhoods in which a dense Zariski
open cuts out a connected nonempty subset. -/
theorem dense_open_connected_basis {D : Set X} (ho : IsOpen D) (hd : Dense D)
    (x : π.An s) (U : Set (π.An s)) (hu : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V ∩ (π.anSupport s) ⁻¹' D) := by
  obtain ⟨f, hf, hn, ha⟩ := dense_germ π s ho hd x
  obtain ⟨e, he⟩ := (π.smoothAt _).exists_anChart (x := x)
  obtain ⟨r, hr, h, hb⟩ := chart_ball e he (inter_mem hu (inter_mem hf.eventually ha))
  refine ⟨_, hb, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (h hy).2.1
  · obtain ⟨w, hw, hw'⟩ := frequently_iff.mp hn hb
    obtain ⟨z, hz, rfl⟩ := hw
    have hF : AnalyticOnNhd ℂ (f ∘ e.symm) (ball (e x) r) := fun y hy =>
      ((h hy).2.2.1.comp (e.symm_regAt (h hy).1)).analyticAt
    rw [← image_inter_preimage]
    refine (isConnected_inter_of_analytic (A := e.symm ⁻¹' ((π.anSupport s) ⁻¹' D))
      (convex_ball _ _) isOpen_ball hF hz hw'
      (fun y hy => (h hy).2.2.2)).image e.symm ?_
    exact e.regOn_symm.continuousOn.mono (fun _ hy => (h hy.1).1)

/-- Zariski density of an open implies analytic density for smooth schemes. -/
theorem dense_open_analytic {D : Set X} (ho : IsOpen D) (hd : Dense D) :
    Dense ((π.anSupport s) ⁻¹' D) := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hu
  obtain ⟨V, _, hv, ⟨y, hy, h⟩, _⟩ := dense_open_connected_basis π s ho hd x U hu
  exact ⟨y, hv hy, h⟩

end StackMHS.Betti
