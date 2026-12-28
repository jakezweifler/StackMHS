module

public import StackMHS.Duality.OpenPDPair
public import StackMHS.Betti.Singular.ZoneTrace
import StackMHS.Betti.Singular.ZonePurity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Cohomology with compact supports in a convex coordinate neighborhood

Every compactly supported cocycle fits inside a compact convex support,
by taking a closed inner neighborhood of the complement and a large ball.
On the latter supports we can use dilation and the local Thom isomorphism.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp Analytic

namespace StackMHS.Betti.OpenPD

variable {X : Type} [TopologicalSpace X] {S T : Set X}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {K : Type} [Field K] {i k n : ℤ}

lemma compact_convex_between {U L : Set E} (hL : IsCompact L) (o : IsOpen U)
    (cv : Convex ℝ U) (s : L ⊆ U) :
    ∃ V, L ⊆ V ∧ V ⊆ U ∧ IsCompact V ∧ Convex ℝ V := by
  obtain ⟨ε,hε,h⟩ := hL.exists_thickening_subset_open o s
  obtain ⟨r,hr⟩ := hL.isBounded.subset_closedBall 0
  let A := {x : E | ∀ y ∈ Uᶜ, ε ≤ dist y x}
  have closed : IsClosed A :=
    by
      have e : A = ⋂ y ∈ Uᶜ, {x | ε ≤ dist y x} := by ext; simp [A]
      rw [e]
      exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le continuous_const (continuous_const.dist continuous_id)
  have inside {x} (hx : x ∈ A) : Metric.ball x ε ⊆ U :=
    fun y hy => by_contra fun hn => (hx y hn).not_gt hy
  have convex : Convex ℝ A := by
    intro x hx y hy a b ha hb hab z hz
    by_contra! hn
    let t := z - (a • x + b • y)
    have norm : ‖t‖ < ε := by rwa [← dist_eq_norm]
    have tx : x+t ∈ U := inside hx (by simpa [Metric.mem_ball,dist_eq_norm] using norm)
    have ty : y+t ∈ U := inside hy (by simpa [Metric.mem_ball,dist_eq_norm] using norm)
    apply hz
    have e : a • (x+t) + b • (y+t) = z := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul]
      exact add_sub_cancel _ _
    exact e ▸ cv tx ty ha hb hab
  exact ⟨Metric.closedBall 0 r ∩ A,fun x hx =>
    ⟨hr hx,fun y hy => le_of_not_gt fun hn => hy (h (Metric.ball_subset_thickening hx ε hn))⟩,
    fun x hx => inside hx.2 (Metric.mem_ball_self hε),
    (isCompact_closedBall _ _).inter_right closed,(convex_closedBall _ _).inter convex⟩

lemma compact_in_chart (e : OpenPartialHomeomorph X E)
    (s : S ⊆ e.source) (o : IsOpen S) (cv : Convex ℝ (e '' S))
    (hT : IsCompact T) (u : T ⊆ S) :
    ∃ V, T ⊆ V ∧ V ⊆ S ∧ IsCompact V ∧ Convex ℝ (e '' V) := by
  obtain ⟨L,hL,hS,c,v⟩ := compact_convex_between
    (hT.image_of_continuousOn (e.continuousOn.mono (u.trans s)))
    (e.isOpen_image_of_subset_source o s) cv (image_mono u)
  have t : L ⊆ e.target := hS.trans (image_subset_iff.mpr fun _ hz => e.map_source (s hz))
  have l : LeftInvOn e.symm e S := fun _ hz => e.left_inv (s hz)
  have r : LeftInvOn e e.symm L := fun _ hz => e.right_inv (t hz)
  refine ⟨e.symm '' L, ?_,(image_mono hS).trans l.image_image.le,
    c.image_of_continuousOn (e.symm.continuousOn.mono t),?_⟩
  · exact (l.mono u).image_image.ge.trans (image_mono hL)
  · rwa [r.image_image]

omit [ProperSpace E] in
lemma contractible_in_chart (e : OpenPartialHomeomorph X E) (s : S ⊆ e.source)
    (cv : Convex ℝ (e '' S)) (h : S.Nonempty) : ContractibleSpace S := by
  have := cv.contractibleSpace (h.image e)
  exact (e.homeomorphOfImageSubsetSource s rfl).contractibleSpace

/-- A single compact set suffices to support a given cohomology class.
Inclusions of supported complexes are injective in every degree. -/
lemma supported_on_compact [CompactSpace X] (x : L K S k) :
    ∃ T, IsCompact T ∧ T ⊆ S ∧
      ∀ V, T ⊆ V → ∀ h : V ⊆ S, ∃ y, send h y = x := by
  obtain ⟨z,hz,rfl⟩ := Cx.cl_surj x
  obtain ⟨a,ha,rfl⟩ := elt_surj z
  refine ⟨_,(isOpen_germ_zero a).isClosed_compl.isCompact,
    (fun _ hx => by_contra fun ht => hx (ha _ ht)),?_⟩
  intro V hV h
  have v : Van (supp V).bd a := fun _ hx => by_contra fun he => hx (hV he)
  have c : (cx K (supp V)).Cycle (elt _ a v) := by
    apply inj (A := K) (i := k+1) h
    rw [← Cx.Hom.comm,incl_elt,hz.d_zero,map_zero]
  exact ⟨_,(Cx.Hom.H_cl (incl h) c).trans (congrArg _ (incl_elt h v))⟩

variable {D U : Type} [TopologicalSpace D] [TopologicalSpace U] [Plots U]
  {b : C(D, X)} {j : C(U, X)} {d : ℕ} (p : CompactPair b j d)

include p
attribute [local instance] Purity.assemblyStep

omit [ProperSpace E] in
lemma compact_vanish (e : OpenPartialHomeomorph X E)
    (s : S ⊆ e.source) (c : IsCompact S) (cv : Convex ℝ (e '' S))
    {x : U} (hx : j x ∈ S) (ne : k ≠ 2*d) : Subsingleton (L K S k) := by
  have := p.regular.t2
  have t := (p.pure_singleton x).thom_bijective K (sub_add_cancel k (2*d))
  have : Subsingleton (cohom K (↥({x} : Set U)) (k-2*d)) :=
    cohom_subsingleton_contractible (by omega)
  have := t.surjective.subsingleton
  have := ((p.near_point x).bijective_of_eq K (p.preimage_point x) k).injective.subsingleton
  have := (Dilation.chart K e s c cv hx k).surjective.subsingleton
  exact (bij_read K c.isClosed k).injective.subsingleton

lemma convex_vanish (e : OpenPartialHomeomorph X E)
    (s : S ⊆ e.source) (o : IsOpen S) (cv : Convex ℝ (e '' S))
    {x : U} (hx : j x ∈ S) (ne : k ≠ 2*d) : Subsingleton (L K S k) := by
  have := p.compact
  suffices h : ∀ z : L K S k, z = 0 from ⟨fun u v => (h u).trans (h v).symm⟩
  intro z
  obtain ⟨T,c,t,u⟩ := supported_on_compact z
  obtain ⟨V,hV,hS,cV,v⟩ := compact_in_chart e s o cv (c.insert (j x))
    (insert_subset hx t)
  obtain ⟨y,rfl⟩ := u V (subset_insert _ _ |>.trans hV) hS
  have := compact_vanish (K := K) p e (hS.trans s) cV v (hV (mem_insert _ _)) ne
  rw [Subsingleton.elim y 0,map_zero]

end StackMHS.Betti.OpenPD
