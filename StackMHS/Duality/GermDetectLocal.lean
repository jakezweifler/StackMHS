module

public import StackMHS.Duality.GermDetectSum

/-!
# A common analytic neighborhood above an arrow

Choose simultaneous inverse branches at a point. The two coordinate
charts need only be locally biholomorphic at that point.
-/

@[expose] public noncomputable section

open Set Function Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace StackMHS.Betti.GermSum.Detect

variable {X R P Y V W : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace V] [TopologicalSpace W]
    [Plots X] [Plots R] [Plots P] [Plots Y] [Plots V] [Plots W]

theorem lift_near {f : P → X} {g : Y → X} {v : P} {y : Y}
    (hf : HolIsoAt f v) (hg : HolIsoAt g y) (e : f v = g y) :
    ∃ h : P → Y, HolIsoAt h v ∧ h v = y ∧ ∀ᶠ z in 𝓝 v, g (h z) = f z := by
  obtain ⟨a,ha,hea,he⟩ := hg.exists_symm
  rw [← e] at ha he
  exact ⟨a ∘ f, ha.comp hf, (congrArg a e).trans hea.self_of_nhds,
    he.comp_tendsto hf.holAt.continuousAt⟩

def onOpen {D : Set P} (o : IsOpen D) (f : P → Y) (hf : ∀ v ∈ D, HolIsoAt f v) :
    C(D,Y) :=
  ⟨f ∘ Subtype.val,continuous_iff_continuousAt.mpr fun v =>
    ((hf v v.2).comp (f := Subtype.val) (HolIsoAt.subtype_val (o.mem_nhds v.2))).holAt.continuousAt⟩

theorem hol_onOpen {D : Set P} (o : IsOpen D) (f : P → Y) (hf : ∀ v ∈ D, HolIsoAt f v)
    (v : D) : HolIsoAt (onOpen o f hf) v :=
  (hf v v.2).comp (f := Subtype.val) (HolIsoAt.subtype_val (o.mem_nhds v.2))

theorem open_onOpen {D : Set P} (o : IsOpen D) (f : P → Y) (hf : ∀ v ∈ D, HolIsoAt f v)
    (inj : InjOn f D) : IsOpenEmbedding (onOpen o f hf) :=
  (HolIsoAt.isLocalHomeomorph (hol_onOpen o f hf)).isOpenEmbedding_of_injective
    (fun a b e => Subtype.ext (inj a.2 b.2 e))

theorem inj_near {f : P → X} {v : P} (hf : HolIsoAt f v) :
    ∃ D ∈ 𝓝 v, InjOn f D := by
  obtain ⟨e,hv,rfl⟩ := hf.exists_chart
  exact ⟨_,e.open_source.mem_nhds hv,fun a ha b hb eq =>
    (e.left_inv ha).symm.trans ((congrArg e.symm eq).trans (e.left_inv hb))⟩

theorem common_neighborhood {s t : C(R,X)} {j : C(W,Y)} {l : C(V,X)}
    {p : C(P,Y)} {q : C(P,X)} {v : P} {y : W} {x : V} {r : R}
    (hp : HolIsoAt p v) (hq : HolIsoAt q v) (hj : HolIsoAt j y) (hl : HolIsoAt l x)
    (hs : HolIsoAt s r) (ht : HolIsoAt t r) (hy : p v = j y) (hr : q v = s r)
    (hx : t r = l x) :
    ∃ (D : Set P) (u : D) (f : C(D,W)) (g : C(D,V)) (k : C(D,R)),
      IsOpenEmbedding f ∧ (∀ a, HolIsoAt f a) ∧ IsOpenEmbedding g ∧ (∀ a, HolIsoAt g a) ∧
      f u = y ∧ g u = x ∧ j.comp f = p.restrict D ∧ s.comp k = q.restrict D ∧
      t.comp k = l.comp g := by
  obtain ⟨f,hf,fy,ef⟩ := lift_near hp hj hy
  obtain ⟨k,hk,kr,ek⟩ := lift_near hq hs hr
  have htk : HolIsoAt t (k v) := kr.symm ▸ ht
  obtain ⟨g,hg,gx,eg⟩ := lift_near (htk.comp hk) hl ((congrArg t kr).trans hx)
  obtain ⟨A,hA,ia⟩ := inj_near hf
  obtain ⟨B,hB,ib⟩ := inj_near hg
  have h : ∀ᶠ z in 𝓝 v, z ∈ A ∧ z ∈ B ∧ HolIsoAt f z ∧ HolIsoAt g z ∧ HolIsoAt k z ∧
      j (f z) = p z ∧ s (k z) = q z ∧ l (g z) = t (k z) :=
    (eventually_mem_set.mpr hA).and ((eventually_mem_set.mpr hB).and
      (hf.eventually.and (hg.eventually.and (hk.eventually.and (ef.and (ek.and eg))))))
  obtain ⟨D,hD,o,hv⟩ := mem_nhds_iff.mp h
  have fd : ∀ z ∈ D, HolIsoAt f z := fun _ hz => (hD hz).2.2.1
  have gd : ∀ z ∈ D, HolIsoAt g z := fun _ hz => (hD hz).2.2.2.1
  have kd : ∀ z ∈ D, HolIsoAt k z := fun _ hz => (hD hz).2.2.2.2.1
  refine ⟨D,⟨v,hv⟩,onOpen o f fd,onOpen o g gd,onOpen o k kd,
    open_onOpen o f fd (ia.mono fun _ hz => (hD hz).1),hol_onOpen o f fd,
    open_onOpen o g gd (ib.mono fun _ hz => (hD hz).2.1),hol_onOpen o g gd,
    fy,gx,?_,?_,?_⟩
  · exact ContinuousMap.ext fun z => (hD z.property).2.2.2.2.2.1
  · exact ContinuousMap.ext fun z => (hD z.property).2.2.2.2.2.2.1
  · exact ContinuousMap.ext fun z => (hD z.property).2.2.2.2.2.2.2.symm

omit [Plots X] [Plots R] [Plots P] [Plots Y] [Plots V] [Plots W] in
theorem pull_common {s t : C(R,X)} {j : C(W,Y)} {l : C(V,X)}
    {p : C(P,Y)} {q : C(P,X)} {D : Set P} {f : C(D,W)} {g : C(D,V)} {k : C(D,R)}
    (ef : j.comp f = p.restrict D) (ek : s.comp k = q.restrict D) (eg : t.comp k = l.comp g)
    {i : ℤ} {c : (cochains X).E i} {z : (cochains Y).E i}
    (hc : (pull s).f i c = (pull t).f i c) (hz : (pull p).f i z = (pull q).f i c) :
    (pull f).f i ((pull j).f i z) = (pull g).f i ((pull l).f i c) := by
  let u : C(D,P) := ⟨Subtype.val, continuous_subtypeVal⟩
  change j.comp f = p.comp u at ef
  change s.comp k = q.comp u at ek
  rw [← pull_comp_apply,ef,pull_comp_apply,hz,← pull_comp_apply,← ek,
    pull_comp_apply,hc,← pull_comp_apply,eg,pull_comp_apply]

end StackMHS.Betti.GermSum.Detect
