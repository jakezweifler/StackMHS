module

public import StackMHS.Duality.GermSumFiber

/-!
# Properly supported pushforward for rational singular germ cochains

Take all the lifts in the support above x. Their local inverse branches
are distinct over a neighborhood of x, and properness on the support
excludes contributions from outside these branches. Each summand has
a local cochain representative. The sums therefore glue, giving a
pushforward which commutes with the cochain differential.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {i j : ℤ} (f : C(E,X)) (hf : IsLocalHomeomorph f)

/-- An open neighborhood of the supported fiber contains all nearby supported fibers. -/
theorem eventually_lifts_mem {S V : Set E} (hp : IsProperMap (S.domRestrict f))
    (ho : IsOpen V) (x : X) (hv : ∀ b : lifts f S x, b.val ∈ V) :
    ∀ᶠ y in 𝓝 x, ∀ e, f e = y → e ∈ S → e ∈ V := by
  let C : Set S := Subtype.val ⁻¹' Vᶜ
  have hc : IsClosed (S.domRestrict f '' C) :=
    hp.isClosedMap _ (ho.isClosed_compl.preimage continuous_subtypeVal)
  have hx : x ∉ S.domRestrict f '' C := by
    rintro ⟨b,hb,rfl⟩
    exact hb (hv ⟨b.val,rfl,b.property⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy e he hs
  exact not_not.mp fun hn => hy ⟨⟨e,hs⟩,hn,he⟩

variable [T2Space E]

private theorem eventually_injective {ι : Type} [Finite ι] {x : X}
    (u : ι → X → E) (p : ι → E) (hp : Function.Injective p)
    (hu : ∀ a, Tendsto (u a) (𝓝 x) (𝓝 (p a))) :
    ∀ᶠ y in 𝓝 x, Function.Injective (fun a => u a y) := by
  have h : ∀ᶠ y in 𝓝 x, ∀ a b, u a y = u b y → a = b := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases e : a = b
    · exact Eventually.of_forall fun _ _ => e
    have hne : ∀ᶠ y in 𝓝 x, u a y ≠ u b y := by
      by_contra h
      exact e (hp (tendsto_nhds_unique_of_frequently_eq (hu a) (hu b) h))
    exact hne.mono fun _ h k => (h k).elim
  exact h.mono fun _ h _ _ => h _ _

include hf in
/-- Enumerate the nearby supported lifts by continuing the finite
supported fiber. A continuing branch can leave the support. -/
theorem local_lifts {S : Set E} (hp : IsProperMap (S.domRestrict f)) (x : X) :
    ∃ u : lifts f S x → X → E,
      (∀ a, Tendsto (u a) (𝓝 x) (𝓝 a.val)) ∧
      ∀ᶠ y in 𝓝 x, (∀ a, f (u a y) = y) ∧ Function.Injective (fun a => u a y) ∧
        ∀ e, f e = y → e ∈ S → e ∈ Set.range (fun a => u a y) := by
  let ι := lifts f S x
  have : Finite ι := finite_lifts f hf hp x
  let u (a : ι) := hf.localInverseAt a.val
  have hu (a : ι) : x ∈ (u a).source := by
    rw [← a.property.1]
    exact hf.apply_self_mem_localInverseAt_source
  have ht (a : ι) : Tendsto (u a) (𝓝 x) (𝓝 a.val) := by
    have he : u a x = a.val :=
      (congrArg (u a) a.property.1.symm).trans hf.localInverseAt_apply_self
    exact he ▸ (u a).continuousAt (hu a)
  let V := ⋃ a : ι, (u a).target
  have hV : IsOpen V := isOpen_iUnion fun a => (u a).open_target
  have hv (a : ι) : a.val ∈ V := mem_iUnion.mpr ⟨a, hf.self_mem_localInverseAt_target⟩
  have hU : ∀ᶠ y in 𝓝 x, ∀ a : ι, y ∈ (u a).source :=
    eventually_all.mpr fun a => (u a).open_source.mem_nhds (hu a)
  refine ⟨fun a => u a, ht, ?_⟩
  filter_upwards [hU, eventually_injective (fun a => u a) Subtype.val Subtype.val_injective ht,
    eventually_lifts_mem f hp hV x hv] with y hy hi hc
  refine ⟨fun a => hf.apply_localInverseAt_of_mem (hy a), hi, ?_⟩
  intro e he hs
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hc e he hs)
  exact ⟨a, hf.injOn_localInverseAt_target ((u a).map_source (hy a)) ha
    ((hf.apply_localInverseAt_of_mem (hy a)).trans he.symm)⟩

theorem value_local (c : (cochains E).E i) (hp : ProperSupport f c) (x : X) :
    ∃ d : (cochains X).E i, ∀ᶠ y in 𝓝 x, (eval y).f i d = value f hf c y := by
  let ι := lifts f (support c) x
  have : Finite ι := finite_lifts f hf hp x
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨u, ht, hu⟩ := local_lifts f hf hp x
  choose d hd using fun a : ι => exists_pull f hf a.val c
  have h : ∀ᶠ y in 𝓝 x, ∀ a : ι,
      (eval (u a y)).f i ((pull f).f i (d a)) = (eval (u a y)).f i c :=
    eventually_all.mpr fun a => (ht a).eventually (hd a)
  refine ⟨∑ a, d a, ?_⟩
  filter_upwards [hu, h] with y hy he
  rw [map_sum, value_eq_sum f hf c y (fun a => u a y) hy.1 hy.2.1 hy.2.2]
  exact Finset.sum_congr rfl fun a _ => (branch_pull_of_eq f hf _ (hy.1 a) c (d a) (he a)).symm

variable [MetrizableSpace X]

theorem exists_push (c : (cochains E).E i) (hp : ProperSupport f c) :
    ∃ d : (cochains X).E i, ∀ x, (eval x).f i d = value f hf c x :=
  exists_of_local _ (value_local f hf c hp)

/-- Sum inverse-branch pullbacks with proper support. -/
def push (c : (cochains E).E i) (hp : ProperSupport f c) : (cochains X).E i :=
  (exists_push f hf c hp).choose

theorem eval_push (c : (cochains E).E i) (hp : ProperSupport f c) (x : X) :
    (eval x).f i (push f hf c hp) = value f hf c x :=
  (exists_push f hf c hp).choose_spec x

theorem support_push (c : (cochains E).E i) (hp : ProperSupport f c) :
    support (push f hf c hp) ⊆ f '' support c := by
  intro x
  contrapose
  rw [notMem_support, eval_push]
  exact value_eq_zero f hf c

theorem push_d (c : (cochains E).E i) (hp : ProperSupport f c) (h : i+1=j) :
    push f hf _ (properSupport_d f hp h) = (cochains X).d h (push f hf c hp) := by
  apply ext
  intro x
  rw [eval_push, value_d f hf hp, ← Cx.Hom.comm, eval_push]

theorem push_add (c d : (cochains E).E i) (hc : ProperSupport f c)
    (hd : ProperSupport f d) (h : ProperSupport f (c+d)) :
    push f hf (c+d) h = push f hf c hc + push f hf d hd := by
  apply ext
  intro x
  rw [eval_push, map_add, eval_push, eval_push, value_add f hf hc hd]

theorem push_zero (h : ProperSupport f (0 : (cochains E).E i)) :
    push f hf _ h = 0 := by
  apply ext
  intro x
  rw [eval_push, map_zero]
  exact value_eq_zero f hf _ (by simp)

theorem compact_push {c : (cochains E).E i} (hc : IsCompact (support c)) :
    IsCompact (support (push f hf c (properSupport_of_compact f hc))) :=
  (hc.image f.continuous).of_isClosed_subset (isClosed_support _) (support_push f hf _ _)

end StackMHS.Betti.GermSum
