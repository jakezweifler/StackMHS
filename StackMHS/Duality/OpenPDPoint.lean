/-
The chart argument in good_open adapts OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/ZoneTrace.lean, lines 257–273.
Use rational coefficients and allow any open subset of the image.
-/
module

public import StackMHS.Duality.OpenPDCompactTrace

/-!
# Compactly supported point classes

A local orientation at a point is a class of germs supported at that point.
On a manifold open the resulting compactly supported classes generate the
entire top cohomology and each integrates to one.
-/

@[expose] public section
noncomputable section

open Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open Betti Zone Zone.Supp Analytic

namespace StackMHS.Betti.OpenPD

open Cx GermSum GermSum.Slice
attribute [local instance] Purity.assemblyStep

variable {X D U Y Z : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
  [TopologicalSpace Y] [TopologicalSpace Z] {S T : Set X} {V : Set Y} {i d : ℕ} {k : ℤ}

/-- A prescribed compact support gives a compactly supported germ. -/
def toCompact (h : IsCompact S) : cx ℚ (supp S) ⟶ₖ compact X :=
  (compactSupport X).lift (forget S)
    (fun _ c => h.of_isClosed_subset (isClosed_support _) (support_forget c))

lemma toCompact_send (hs : IsCompact S) (ht : IsCompact T) (u : S ⊆ T) (x : L ℚ S k) :
    (toCompact ht).H k (send u x) = (toCompact hs).H k x := by
  have e : (toCompact ht).comp (incl u) = toCompact hs :=
    Hom.ext fun _ z => (compactSupport X).val_ext (forget_incl u z)
  change (toCompact ht).H k ((incl u).H k x) = _
  rw [← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,e]

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma pre_supp {f : Y → X} (m : MapsTo f Vᶜ Sᶜ) :
    pre f (supp S) ≤ supp V := pre_rel m

lemma pull_forget (f : C(Y,X)) (m : MapsTo f Vᶜ Sᶜ) :
    (pull f).comp (forget S) = (forget V).comp (pullZ f (pre_supp m)) :=
  (pullZ_relax _ _ _).trans (relax_pullZ _ _ _).symm

lemma properPull_toCompact (f : C(Y,X)) (hf : IsProperMap f) (m : MapsTo f Vᶜ Sᶜ)
    (hs : IsCompact S) (hv : IsCompact V) (x : L ℚ S k) :
    (compactProperPull f hf).H k ((toCompact hs).H k x) =
      (toCompact hv).H k (pullZH f (pre_supp m) x) := by
  have e : (compactProperPull f hf).comp (toCompact hs) =
      (toCompact hv).comp (pullZ f (pre_supp m)) :=
    Hom.ext fun i z => (compactSupport Y).val_ext
      (congrArg (fun a => a.f i z) (pull_forget f m))
  rw [pullZH_apply,← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,e,Cx.Hom.comp_H]
  rfl

lemma compactRead_send [CompactSpace X] (f : C(Y,X)) (hf : IsOpenEmbedding f)
    (m : MapsTo f Vᶜ Sᶜ) (u : S ⊆ range f) (hv : IsCompact V) (x : L ℚ S k) :
    (compactRead f hf rfl).H k (send u x) = (toCompact hv).H k (pullZH f (pre_supp m) x) := by
  have e : (compactRead f hf rfl).comp (incl u) =
      (toCompact hv).comp (pullZ f (pre_supp m)) := by
    apply Hom.ext
    intro i z
    apply (compactSupport Y).val_ext
    change (pull f).f i ((forget _).f i ((incl u).f i z)) =
      ((forget V).comp (pullZ f (pre_supp m))).f i z
    rw [forget_incl,← pull_forget f m]
    rfl
  change (compactRead f hf rfl).H k ((incl u).H k x) = _
  rw [pullZH_apply,← AddMonoidHom.comp_apply,← Cx.Hom.comp_H,e,Cx.Hom.comp_H]
  rfl

/-- Local complex orientation, expressed by a class supported at a point. -/
def orientation [Plots Y] [T2Space Y] (d : ℕ) (y : Y) : L ℚ {y} (2*d) :=
  ((bij_read ℚ (isClosed_singleton (x := y)) _).surjective (theta ℚ d {y})).choose

lemma read_orientation [Plots Y] [T2Space Y] (d : ℕ) (y : Y) :
    readSub (orientation d y) = theta ℚ d {y} :=
  ((bij_read ℚ (isClosed_singleton (x := y)) _).surjective (theta ℚ d {y})).choose_spec

/-- The compactly supported class of a point. -/
def compactPoint [Plots Y] [T2Space Y] (d : ℕ) (y : Y) : (compact Y).H (2*d) :=
  (toCompact isCompact_singleton).H _ (orientation d y)

variable [Plots U] {b : C(D, X)} {j : C(U, X)} (p : CompactPair b j d)
  (f : C(Y,U)) (hf : IsOpenEmbedding f)

lemma good_open (o : IsOpen S) (h : S ⊆ range j) : (p.seeds ℚ).Good S := by
  have := p.regular.metrizable
  have := p.compact
  apply Seeds.Good.of_local o
  intro y hy
  obtain ⟨x,rfl⟩ := h hy
  have : Nonempty U := ⟨x⟩
  let u := p.openEmbedding.toOpenPartialHomeomorph j
  obtain ⟨c,hx⟩ := p.dim x
  let e := u.symm.trans c.toOpenPartialHomeomorph
  have sub : e.source ⊆ range j := by
    rw [show e.source = _ from u.symm.trans_source _]
    exact fun _ hz => ⟨_,u.right_inv hz.1⟩
  refine ⟨e.source,?_,fun _ w s => p.good_chart ℚ e (s.trans sub) s w⟩
  rw [e.open_source.interior_eq,show e.source = _ from u.symm.trans_source _]
  refine ⟨u.map_source (show x ∈ _ from trivial),?_⟩
  change u.symm (u x) ∈ c.source
  rwa [u.left_inv trivial]

variable [Plots Y] [T2Space Y]

theorem supportEquiv_gen (y : Y) (hy : HolIsoAt f y) :
    supportEquiv p f hf _ ((p.seeds ℚ).gen (f y) (mem_range_self (f := j.comp f) y)) =
      compactPoint d y := by
  have := p.compact
  have tr := (p.pure_singleton (f y)).normal.transverse
    (f := f) (show f ⁻¹' {f y} = {y} by ext; exact hf.injective.eq_iff)
    (fun a h => (show a = y from h).symm ▸ hy)
  have ps : PureSupport d ({y} : Set Y) :=
    .singleton (p.regular_open.of_isOpenEmbedding hf) (hy.hasDim_iff.mpr (p.dim _))
  have m : MapsTo (j.comp f) {y}ᶜ {j (f y)}ᶜ :=
    fun a ha h => ha (hf.injective (p.openEmbedding.injective h))
  rw [supportEquiv_apply,Seeds.gen,compactRead_send _ _ m _ isCompact_singleton]
  apply congrArg ((toCompact isCompact_singleton).H _)
  apply (bij_read ℚ isClosed_singleton _).injective
  erw [read_orientation,← subPull_readSub (j.comp f) m,p.readPoint ℚ (f y)]
  refine (subPull_comp_apply ℚ f tr.compl j (p.mapsTo_point (f y)) (p.localPoint ℚ (f y))).symm.trans ?_
  rw [p.subPull_localPoint ℚ (f y)]
  exact ps.subPull_theta ℚ (p.pure_singleton _) tr

theorem compactTrace_point (y : Y) (hy : HolIsoAt f y) :
    compactTrace p f hf (compactPoint d y) = 1 := by
  rw [← supportEquiv_gen p f hf y hy,compactTrace_support]
  exact trace_gen _ _ _ _ _

include p hf in
theorem compactPoint_span (h : ∀ y, HolIsoAt f y)
    (M : Submodule ℚ ((compact Y).H (2*d)))
    (points : ∀ y : Y, compactPoint d y ∈ M) (z : (compact Y).H (2*d)) : z ∈ M := by
  obtain ⟨w,rfl⟩ := (supportEquiv p f hf _).surjective z
  have g := good_open p (p.openEmbedding.comp hf).isOpen_range (range_comp_subset j f)
  refine g.span (M.comap (supportEquiv p f hf _).toLinearMap) ?_ w
  intro x hx
  obtain ⟨y,hy⟩ := hx
  obtain rfl : f y = x := p.openEmbedding.injective hy
  exact (show supportEquiv p f hf _ _ ∈ M by
    rw [supportEquiv_gen p f hf y (h y)]
    exact points y)

include p hf in
theorem compactTrace_ext (h : ∀ y, HolIsoAt f y)
    {r s : Module.Dual ℚ ((compact Y).H (2*d))}
    (points : ∀ y : Y, r (compactPoint d y) = s (compactPoint d y)) :
    r = s :=
  LinearMap.ext (compactPoint_span p f hf h (r.eqLocus s) points)

end StackMHS.Betti.OpenPD
