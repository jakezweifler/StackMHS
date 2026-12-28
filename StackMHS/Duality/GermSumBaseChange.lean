module

public import StackMHS.Duality.GermSum

/-!
# Base change for properly supported germ sums

An underlying pullback square with vertical local homeomorphisms is
a topological pullback. We use its convergence criterion to transport
properness on the support. Pointwise, base change is reindexing the
finite sum by the bijection of fibers.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {B E X Y : Type} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace Y] {i : ℤ}
    (f : C(E,X)) (hf : IsLocalHomeomorph f) (q : C(B,Y)) (hq : IsLocalHomeomorph q)
    (k : C(B,E)) (g : C(Y,X)) (w : ∀ b, f (k b) = g (q b))
    (pb : ∀ e y, f e = g y → ∃! b, k b = e ∧ q b = y)

include hf hq w pb in
theorem tendsto_of_square {A : Type} {l : Filter A} (z : A → B) (b : B)
    (hk : Tendsto (k ∘ z) l (𝓝 (k b))) (hy : Tendsto (q ∘ z) l (𝓝 (q b))) :
    Tendsto z l (𝓝 b) := by
  let u := hq.localInverseAt b
  have hu : q b ∈ u.source := hq.apply_self_mem_localInverseAt_source
  have ht : Tendsto u (𝓝 (q b)) (𝓝 b) := by
    have he : u (q b) = b := hq.localInverseAt_apply_self
    have hu' : Tendsto u (𝓝 (q b)) (𝓝 (u (q b))) := u.continuousAt hu
    rwa [he] at hu'
  obtain ⟨V, ho, hv, hi⟩ := hf.isLocallyInjective (k b)
  apply (ht.comp hy).congr'
  filter_upwards [hy.eventually_mem (u.open_source.mem_nhds hu),
    hk.eventually_mem (ho.mem_nhds hv),
    ((k.continuous.tendsto _).comp (ht.comp hy)).eventually_mem (ho.mem_nhds hv)]
    with a ha hz hu'
  have hq' : q (u (q (z a))) = q (z a) := hq.apply_localInverseAt_of_mem ha
  have hk' : k (u (q (z a))) = k (z a) := hi hu' hz (by
    change f (k (u (q (z a)))) = f (k (z a))
    rw [w,w,hq'])
  exact (pb _ _ (w (z a))).unique ⟨hk',hq'⟩ ⟨rfl,rfl⟩

include hf hq w pb in
theorem proper_baseChange {S : Set E} (hp : IsProperMap (S.domRestrict f)) :
    IsProperMap ((k ⁻¹' S).domRestrict q) := by
  refine isProperMap_iff_ultrafilter.mpr
    ⟨q.continuous.comp continuous_subtypeVal, ?_⟩
  intro U y h
  let P := k ⁻¹' S
  let z : P → B := Subtype.val
  let v : P → S := fun a => ⟨k (z a), a.property⟩
  have hv : Tendsto (S.domRestrict f) (Ultrafilter.map v U) (𝓝 (g y)) := by
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact ((g.continuous.tendsto _).comp h).congr'
      (Eventually.of_forall fun a => (w (z a)).symm)
  obtain ⟨e, he, hl⟩ := hp.ultrafilter_le_nhds_of_tendsto hv
  obtain ⟨b, hb, hy⟩ := (pb e.val y he).exists
  have hbs : b ∈ P := show k b ∈ S by rw [hb]; exact e.property
  refine ⟨⟨b,hbs⟩, hy, ?_⟩
  rw [← tendsto_id', tendsto_subtype_rng]
  apply tendsto_of_square f hf q hq k g w pb z b
  · rw [hb]
    exact (continuous_subtypeVal.tendsto e).comp (show Tendsto v U (𝓝 e) from hl)
  · rw [hy]
    exact h

include hf hq w pb in
theorem properSupport_pull {c : (cochains E).E i} (hp : ProperSupport f c) :
    ProperSupport q ((pull k).f i c) :=
  properSupport_of_subset q (proper_baseChange f hf q hq k g w pb hp) (support_pull k c)

include w in
abbrev liftMap (y : Y) (b : fiber q y) : fiber f (g y) :=
  ⟨k b.val, (w _).trans (congrArg g b.property)⟩

include pb w in
theorem liftMap_bijective (y : Y) : Function.Bijective (liftMap f q k g w y) := by
  constructor
  · intro a b h
    have he : k a.val = k b.val := congrArg Subtype.val h
    exact Subtype.ext ((pb _ _ (liftMap f q k g w y b).property).unique
      ⟨he,a.property⟩ ⟨rfl,b.property⟩)
  · intro e
    obtain ⟨b,hb,hy⟩ := (pb e.val y e.property).exists
    exact ⟨⟨b,hy⟩,Subtype.ext hb⟩

theorem term_baseChange (c : (cochains E).E i) (y : Y) (b : fiber q y) :
    term q hq ((pull k).f i c) y b =
      (Zone.stalkPull g y).f i (term f hf c (g y) (liftMap f q k g w y b)) := by
  obtain ⟨d, hd⟩ := exists_pull f hf (k b.val) c
  have hw : f.comp k = g.comp q := ContinuousMap.ext w
  have he : (eval b.val).f i ((pull q).f i ((pull g).f i d)) =
      (eval b.val).f i ((pull k).f i c) := by
    rw [← pull_comp_apply, ← hw, pull_comp_apply, eval_pull, hd.self_of_nhds, eval_pull]
  exact (branch_pull_of_eq q hq _ b.property _ _ he).trans ((eval_pull g d y).trans
    (congrArg _ (branch_pull_of_eq f hf _ (liftMap f q k g w y b).property _ _
      hd.self_of_nhds).symm))

include pb w in
theorem value_baseChange (c : (cochains E).E i) (hp : ProperSupport f c) (y : Y) :
    value q hq ((pull k).f i c) y = (Zone.stalkPull g y).f i (value f hf c (g y)) := by
  rw [value, value, AddMonoidHom.map_finsum _ (term_finite f hf hp _)]
  exact finsum_eq_of_bijective _ (liftMap_bijective f q k g w pb y)
    (term_baseChange f hf q hq k g w c y)

variable [T2Space B] [T2Space E] [MetrizableSpace X] [MetrizableSpace Y]

/-- Pullback commutes with a properly supported sum. -/
theorem pull_push (c : (cochains E).E i) (hp : ProperSupport f c) :
    (pull g).f i (push f hf c hp) =
      push q hq ((pull k).f i c) (properSupport_pull f hf q hq k g w pb hp) := by
  apply ext
  intro y
  rw [eval_pull, eval_push, eval_push, value_baseChange f hf q hq k g w pb c hp]

end StackMHS.Betti.GermSum
