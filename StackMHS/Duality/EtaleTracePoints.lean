/-
The complement argument in relPullH_point adapts OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/Trace.lean, CompactPair.relPullH_point.
Here the pullback sums over a finite fibre in place of a single point.
-/
module

public import StackMHS.Duality.Assembly

/-!
# Additivity of the complex orientation class over finite sets

At each point of a finite support, restrict to the complement of the other
points. The corresponding singleton class restricts to the orientation
class there and all the other summands vanish. Local detection for the
Thom class then gives the global sum, including the empty support.
-/

@[expose] public noncomputable section

open Set Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.Analytic

namespace StackMHS.Betti.EtaleTrace

variable (R : Type) [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem zero_univ {i : ℤ} (a : subH R (univ : Set X) i) : a = 0 := by
  have hv : IsHomeomorph (subVal (univ : Set X)) :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨.subtypeVal, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  have h := pullH_bijective R _ hv
  obtain ⟨y, hy⟩ := (exact_δH_πH R _ (sub_add_cancel i 1) a).mp
    ((h i).1 (by rw [pullH_πH, map_zero]))
  obtain ⟨z, rfl⟩ := (h _).2 y
  rw [← hy, δH_pullH]

/-- A restriction avoiding the support vanishes. -/
theorem subPull_zero {S : Set X} {T : Set Y} {i : ℤ}
    (f : C(X, Y)) (h : MapsTo f S T) (ha : range f ⊆ T) (x : subH R T i) :
    subPull R f h i x = 0 := by
  have ht : MapsTo f univ T := fun x _ => ha (mem_range_self x)
  exact (subForget_subPull R (subset_univ S) f ht x).symm.trans
    (by rw [zero_univ R (subPull R f ht i x), map_zero])

variable [Plots X] {d : ℕ} {S : Set X}

/-- View a local point class as a class supported on the finite set. -/
def summand (d : ℕ) (x : S) : subH R Sᶜ (2*d) :=
  subForget R (compl_subset_compl.mpr (singleton_subset_iff.mpr x.2)) _ (theta R d {x.val})

private theorem one_point (hs : PureSupport d S) (x : S)
    (hx : PureSupport d ({x.val} : Set X)) {W : Set X} (hw : IsOpen W)
    (he : subVal W ⁻¹' {x.val} = subVal W ⁻¹' S) :
    subPull R (subVal W) (mapsTo_preimage _ Sᶜ) _ (theta R d S) =
      subPull R (subVal W) (mapsTo_preimage _ Sᶜ) _ (summand R d x) := by
  have tr := hx.normal.transverse (f := subVal W) he
    (fun y _ => .subtype_val (hw.mem_nhds y.2))
  rw [summand, subPull_subForget]
  exact ((hs.subtype hw).subPull_theta R hs (hs.normal.transverse_subVal hw)).trans
    ((hs.subtype hw).subPull_theta R hx tr).symm

/-- The orientation class of a finite support is the sum of the classes
of its points, with each class extended to that support. -/
theorem theta_sum [Fintype S] (hs : PureSupport d S) (hd : PureDim X d) :
    theta R d S = ∑ x : S, summand R d x := by
  classical
  have := hs.regular.t2
  apply ThetaPurity.detected hs
  intro z hz
  let x : S := ⟨z, hz⟩
  let W : Set X := (S \ {z})ᶜ
  have ho : IsOpen W := ((Set.toFinite S).sdiff (t := {z})).isClosed.isOpen_compl
  have he : subVal W ⁻¹' {x.val} = subVal W ⁻¹' S := by
    ext y
    exact ⟨fun e => show y.val ∈ S from (show y.val = z from e).symm ▸ hz,
      fun h => Classical.byContradiction fun hn => y.property ⟨h, hn⟩⟩
  refine ⟨W, ho, fun h => h.2 rfl, ?_⟩
  rw [map_sum, Finset.sum_eq_single x]
  · exact one_point R hs x (.singleton hs.regular (hd _)) ho he
  · intro y _ hy
    rw [summand, subPull_subForget]
    apply subPull_zero
    rintro _ ⟨u, rfl⟩ (h : u.val = y.val)
    exact u.property ⟨h.symm ▸ y.property, fun e => hy (Subtype.ext (h.symm.trans e))⟩
  · simp

end StackMHS.Betti.EtaleTrace

namespace StackMHS.Betti.EtaleTrace

variable (R : Type) [CommRing R] {X D U Y E V : Type}
    [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
    [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace V]
    [Plots U] [Plots V] {b : C(D, X)} {j : C(U, X)} {c : C(E, Y)} {k : C(V, Y)}
    {d : ℕ} (p : CompactPair b j d) (q : CompactPair c k d)
    (f : C(X, Y)) (r : C(D, E)) (e : f.comp b = c.comp r)
    (t : C(U, V)) (sq : f.comp j = k.comp t)

private theorem avoids_image (p : CompactPair b j d) (S : Set U) : range b ⊆ (j '' S)ᶜ := by
  rintro _ hb ⟨x, _, rfl⟩
  exact p.avoid_point x hb rfl

omit [Plots U] in
private theorem avoids_other (S : Set U) (x : S) : (j '' S)ᶜ ⊆ {j x.val}ᶜ :=
  compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_image_of_mem j x.property))

private theorem restriction_summand (p : CompactPair b j d) (S : Set U) (x : S)
    (hj : MapsTo j Sᶜ (j '' S)ᶜ) :
    subPull R j hj _
      (subForget R (avoids_other S x) _ (p.localPoint R x.val)) = summand R d x := by
  rw [subPull_subForget, summand, ← p.subPull_localPoint R, subForget_subPull]

include p sq in
/-- Pullback of a point class is the sum of the classes of all its lifts
if the open map is locally biholomorphic at those lifts. -/
theorem relPullH_point (y : V) (S : Set U) [Fintype S]
    (hs : t ⁻¹' {y} = S) (ht : ∀ x ∈ S, HolIsoAt t x) :
    relPullH R b c f r e _ (q.point R y) = ∑ x : S, p.point R x.val := by
  have hu := p.regular_open.t2
  have hx := p.regular.t2
  have tr := (q.pure_singleton y).normal.transverse (f := t) hs ht
  have ps : PureSupport d S := ⟨p.regular_open, .discrete, (toFinite S).isClosed, tr.normal⟩
  have hm : MapsTo f (j '' S)ᶜ {k y}ᶜ := by
    intro z hz h
    by_cases hb : z ∈ range b
    · obtain ⟨a, rfl⟩ := hb
      exact q.avoid_point _ (mem_range_self (r a)) ((DFunLike.congr_fun e a).symm.trans h)
    · obtain ⟨a, rfl⟩ := p.cover hb
      exact hz ⟨a, hs.le (q.openEmbedding.injective ((DFunLike.congr_fun sq a).symm.trans h)), rfl⟩
  have hj : j ⁻¹' (j '' S)ᶜ = Sᶜ := by
    rw [preimage_compl, preimage_image_eq _ p.openEmbedding.injective]
  have ho : IsOpen (j '' S)ᶜ := ((toFinite S).image j).isClosed.isOpen_compl
  have hsum : subPull R f hm _ (q.localPoint R y) =
      ∑ x : S, subForget R (avoids_other S x) _ (p.localPoint R x.val) := by
    apply ((p.near (avoids_image p S) ho).bijective_of_eq R hj _).1
    rw [map_sum]
    simp only [restriction_summand, subPull_comp_apply, sq]
    rw [← subPull_comp_apply R t tr.compl k (q.mapsTo_point y), q.subPull_localPoint R,
      ps.subPull_theta R (q.pure_singleton y) tr, theta_sum R ps p.dim]
  rw [CompactPair.point, relPullH_fromSub _ (avoids_image p S) _ _ _ _ _ hm, hsum, map_sum]
  exact Finset.sum_congr rfl fun _ _ => fromSub_forget _ _ _ _

include p sq in
/-- Every point of the fiber contributes one to the trace. -/
theorem trace_relPullH_point (y : V) (hf : (t ⁻¹' {y}).Finite)
    (ht : ∀ x ∈ t ⁻¹' {y}, HolIsoAt t x) :
    traceMap R b j d (relPullH R b c f r e _ (q.point R y)) =
      (Nat.card (t ⁻¹' {y}) : R) := by
  let := hf.fintype
  rw [relPullH_point R p q f r e t sq y _ rfl ht, map_sum]
  simp [p.traceMap_point R, Nat.card_eq_fintype_card]

include p q sq in
/-- Pullback under a local biholomorphism of constant finite degree
multiplies the top compactly supported trace by that degree. -/
theorem trace_relPullH (ht : ∀ x, HolIsoAt t x) (hf : ∀ y, (t ⁻¹' {y}).Finite)
    {N : ℕ} (hn : ∀ y, Nat.card (t ⁻¹' {y}) = N)
    (a : relCohom R c (2*d)) :
    traceMap R b j d (relPullH R b c f r e _ a) = (N : R) * traceMap R c k d a := by
  have he : traceMap R b j d ∘ₗ relPullH R b c f r e _ = (N : R) • traceMap R c k d := by
    refine LinearMap.ext_on_range (q.span_point R) fun y => ?_
    rw [LinearMap.comp_apply, trace_relPullH_point R p q f r e t sq y (hf y) (fun x _ => ht x),
      hn, LinearMap.smul_apply, q.traceMap_point R, smul_eq_mul, mul_one]
  exact DFunLike.congr_fun he a

include p q sq in
/-- Simultaneous pullback multiplies the Poincaré pairing by the degree. -/
theorem dualPair_relPullH {i l : ℤ} (h : i + l = 2*d)
    (ht : ∀ x, HolIsoAt t x) (hf : ∀ y, (t ⁻¹' {y}).Finite)
    {N : ℕ} (hn : ∀ y, Nat.card (t ⁻¹' {y}) = N)
    (x : cohom R V i) (a : relCohom R c l) :
    dualPair b j d h (pullH R t i x) (relPullH R b c f r e l a) =
      (N : R) * dualPair c k d h x a := by
  rw [dualPair_apply, dualPair_apply,
    ← p.relPullH_supportCup h q.toSupportPair _ _ _ _ sq,
    trace_relPullH R p q f r e t sq ht hf hn]

end StackMHS.Betti.EtaleTrace
