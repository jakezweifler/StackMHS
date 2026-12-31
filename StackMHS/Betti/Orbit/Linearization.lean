/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Descent/Linearization.lean,
Git blob 5db70703044e35e849ec493879cd395b91d8f988.
-/
module

public import StackMHS.Betti.An.IFT
public import StackMHS.Betti.An.Smooth
public import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# Linearizing the stabilizer

In a chart at a fixed point, average the coordinates after applying the
inverse tangent representation. The resulting map intertwines the action
with its derivative and has invertible derivative at the center.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Analytic
open Topology Filter Function

namespace StackMHS.OrbitComparison

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [Plots X]
    {Γ : Type} [Group Γ] (ρ : Γ →* (X ≃ₜ X))
    (x : X) (fix : ∀ g, ρ g x = x) (hol : ∀ g, HolIsoAt (ρ g) x)
    {n : ℕ} (e : Chart X (Cn n)) (he : x ∈ e.source)

/-- Action in local coordinates. Only the germs at e x form an action. -/
def inCoords (g : Γ) (z : Cn n) := e (ρ g (e.symm z))

def tangent (g : Γ) := fderiv ℂ (inCoords ρ e g) (e x)

include he fix in
theorem coords_fix (g : Γ) : inCoords ρ e g (e x) = e x := by
  rw [inCoords,e.left_inv he,fix]

include he hol fix in
theorem coords_analytic (g : Γ) : AnalyticAt ℂ (inCoords ρ e g) (e x) := by
  have h₁ : HolIsoAt (ρ g) (e.symm (e x)) := by rw [e.left_inv he]; exact hol _
  have h₂ : HolIsoAt e (ρ g (e.symm (e x))) := by
    rw [e.left_inv he,fix]
    exact e.holIsoAt he
  exact ((h₂.comp h₁).comp (e.symm.holIsoAt (e.map_source he))).holAt.analyticAt

include he in
theorem tangent_one : tangent ρ x e 1 = ContinuousLinearMap.id ℂ (Cn n) := by
  have h : inCoords ρ e 1 =ᶠ[𝓝 (e x)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source he)] with z hz
    rw [inCoords,map_one]
    exact e.right_inv hz
  exact h.fderiv_eq.trans fderiv_id

include he hol fix in
theorem tangent_mul (g k : Γ) :
    tangent ρ x e (g*k) = (tangent ρ x e g).comp (tangent ρ x e k) := by
  have h : inCoords ρ e (g*k) =ᶠ[𝓝 (e x)] inCoords ρ e g ∘ inCoords ρ e k := by
    have hs := ((ρ k).continuous.continuousAt.comp
      (e.symm.holIsoAt (e.map_source he)).holAt.continuousAt).preimage_mem_nhds
        (e.open_source.mem_nhds (show ρ k (e.symm (e x)) ∈ e.source by
          rw [e.left_inv he, fix]; exact he))
    filter_upwards [hs] with z hz
    change e (ρ (g*k) (e.symm z)) = e (ρ g (e.symm (e (ρ k (e.symm z)))))
    rw [e.left_inv (show ρ k (e.symm z) ∈ e.source from hz),map_mul]
    rfl
  have hg := (coords_analytic ρ x fix hol e he g).differentiableAt
  have hk := (coords_analytic ρ x fix hol e he k).differentiableAt
  unfold tangent
  rw [h.fderiv_eq, fderiv_comp _ _ hk, coords_fix ρ x fix e he]
  rwa [coords_fix ρ x fix e he]

variable [Fintype Γ]

/-- Unnormalized sum, so its derivative in the original chart is |Γ| times id. -/
def averaged (y : X) : Cn n :=
  ∑ g : Γ, tangent ρ x e g⁻¹ (e (ρ g y) - e x)

include fix in
theorem averaged_center : averaged ρ x e x = 0 := by
  simp [averaged,fix]

include he hol fix in
theorem averaged_action (k : Γ) (y : X) :
    averaged ρ x e (ρ k y) = tangent ρ x e k (averaged ρ x e y) := by
  unfold averaged
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulRight k)
    (fun g => tangent ρ x e k (tangent ρ x e g⁻¹ (e (ρ g y) - e x)))]
  apply Finset.sum_congr rfl
  intro g _
  change _ = tangent ρ x e k (tangent ρ x e (g*k)⁻¹ (e (ρ (g*k) y) - e x))
  rw [← ContinuousLinearMap.comp_apply, ← tangent_mul ρ x fix hol e he, mul_inv_rev,
    mul_inv_cancel_left,map_mul]
  rfl

include he hol fix in
theorem averaged_iso : HolIsoAt (averaged ρ x e) x := by
  let t (g : Γ) (z : Cn n) := tangent ρ x e g⁻¹ (inCoords ρ e g z - e x)
  have ht (g : Γ) : AnalyticAt ℂ (t g) (e x) :=
    ((tangent ρ x e g⁻¹).analyticAt _).comp
      ((coords_analytic ρ x fix hol e he g).sub analyticAt_const)
  have hd (g : Γ) : HasFDerivAt (t g) (ContinuousLinearMap.id ℂ (Cn n)) (e x) := by
    have h : HasFDerivAt (t g) ((tangent ρ x e g⁻¹).comp (tangent ρ x e g)) (e x) :=
      (tangent ρ x e g⁻¹).hasFDerivAt.comp _
        (((coords_analytic ρ x fix hol e he g).differentiableAt.hasFDerivAt).sub_const (e x))
    rwa [← tangent_mul ρ x fix hol e he,inv_mul_cancel,tangent_one ρ x e he] at h
  have hi : HolIsoAt (averaged ρ x e ∘ e.symm) (e x) := by
    apply HolIsoAt.of_fderiv_bijective
    · exact holAt_of_analyticAt (Finset.analyticAt_fun_sum _ (f := t) (fun g _ => ht g))
    · change Bijective (fderiv ℂ (fun z => ∑ g : Γ, t g z) (e x))
      rw [(HasFDerivAt.fun_sum (A := t) (u := Finset.univ) (fun g _ => hd g)).fderiv]
      have hn : (Fintype.card Γ : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have heq : ⇑(∑ _g : Γ, ContinuousLinearMap.id ℂ (Cn n)) =
          fun z => (Fintype.card Γ : ℂ) • z := by
        funext z
        rw [Finset.sum_const, Finset.card_univ]
        exact (Nat.cast_smul_eq_nsmul ℂ (Fintype.card Γ) z).symm
      rw [heq]
      exact (LinearEquiv.smulOfNeZero ℂ (Cn n) _ hn).bijective
  apply (hi.comp (e.holIsoAt he)).congr
  filter_upwards [e.open_source.mem_nhds he] with y hy
  simp only [comp_apply,e.left_inv hy]

end StackMHS.OrbitComparison
