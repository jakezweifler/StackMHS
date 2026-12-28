module

public import StackMHS.Duality.GermSumBranch

/-!
# Summation at a single fiber

Properness is needed only on the support of a cochain. The resulting
fiber meets the support in a compact discrete set. We can compute the
sum by any finite list of distinct lifts containing these points.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {i j : ℤ} (f : C(E,X)) (hf : IsLocalHomeomorph f)

/-- Properness of the map on the support of a cochain. -/
abbrev ProperSupport (c : (cochains E).E i) :=
  IsProperMap ((support c).domRestrict f)

theorem proper_of_subset {S T : Set E} (hs : IsClosed S) (h : S ⊆ T)
    (hp : IsProperMap (T.domRestrict f)) : IsProperMap (S.domRestrict f) :=
  hp.comp (IsClosedEmbedding.inclusion h (hs.preimage continuous_subtypeVal)).isProperMap

theorem properSupport_of_subset {S : Set E} (hp : IsProperMap (S.domRestrict f))
    {c : (cochains E).E i} (h : support c ⊆ S) : ProperSupport f c :=
  proper_of_subset f (isClosed_support c) h hp

theorem properSupport_d {c : (cochains E).E i} (hp : ProperSupport f c) (h : i+1=j) :
    ProperSupport f ((cochains E).d h c) :=
  properSupport_of_subset f hp (support_d c h)

theorem properSupport_of_compact [T2Space X] {c : (cochains E).E i}
    (hc : IsCompact (support c)) : ProperSupport f c := by
  have := isCompact_iff_compactSpace.mp hc
  exact (f.continuous.comp continuous_subtypeVal).isProperMap

abbrev fiber (x : X) := {e : E // f e = x}

abbrev lifts (S : Set E) (x : X) := {e : E // f e = x ∧ e ∈ S}

include hf in
theorem finite_lifts {S : Set E} (hp : IsProperMap (S.domRestrict f)) (x : X) :
    Finite (lifts f S x) := by
  have h : IsCompact {e : E | f e = x ∧ e ∈ S} := by
    have hc := (hp.isCompact_preimage (isCompact_singleton (x := x))).image continuous_subtypeVal
    have he : (Subtype.val '' (S.domRestrict f ⁻¹' {x})) = {e : E | f e = x ∧ e ∈ S} := by
      ext e
      constructor
      · rintro ⟨b, hb, rfl⟩
        exact ⟨hb, b.property⟩
      · rintro ⟨he, hs⟩
        exact ⟨⟨e,hs⟩,he,rfl⟩
    exact he ▸ hc
  refine (h.finite (isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_)).to_subtype
  intro e he
  obtain ⟨V, ho, hv, hi⟩ := hf.isLocallyInjective e
  refine ⟨V, ho, Set.ext fun b => ⟨fun hb => hi hb.1 hv (hb.2.1.trans he.1.symm), ?_⟩⟩
  rintro rfl
  exact ⟨hv, he⟩

/-- Contribution of one inverse branch. -/
def term (c : (cochains E).E i) (x : X) (b : fiber f x) : (Zone.stalk ℚ x).E i :=
  (branch f hf b.val b.property).f i ((eval b.val).f i c)

theorem term_zero {c : (cochains E).E i} {x : X} {b : fiber f x}
    (hb : b.val ∉ support c) : term f hf c x b = 0 := by
  rw [term, (notMem_support c _).mp hb, map_zero]

theorem term_finite {c : (cochains E).E i} (hp : ProperSupport f c) (x : X) :
    Function.HasFiniteSupport (term f hf c x) := by
  have := finite_lifts f hf hp x
  let p : lifts f (support c) x → fiber f x := fun b => ⟨b.val, b.property.1⟩
  apply (Set.finite_range p).subset
  intro b hb
  have hs : b.val ∈ support c := by
    by_contra h
    exact hb (term_zero f hf h)
  exact ⟨⟨b.val,b.property,hs⟩,rfl⟩

/-- The sum over a fiber, used when the terms have finite support. -/
def value (c : (cochains E).E i) (x : X) : (Zone.stalk ℚ x).E i :=
  ∑ᶠ b : fiber f x, term f hf c x b

/-- Evaluate on any finite list of distinct lifts containing all the
points of the support over x. Other entries contribute zero. -/
theorem value_eq_sum {ι : Type} [Fintype ι] (c : (cochains E).E i) (x : X)
    (u : ι → E) (hu : ∀ a, f (u a) = x) (hi : Function.Injective u)
    (hc : ∀ e, f e = x → e ∈ support c → e ∈ Set.range u) :
    value f hf c x = ∑ a, (branch f hf (u a) (hu a)).f i ((eval (u a)).f i c) := by
  classical
  let v : ι → fiber f x := fun a => ⟨u a, hu a⟩
  have hv : Function.Injective v := fun a b h => hi (congrArg Subtype.val h)
  have h : Function.support (term f hf c x) ⊆ ↑(Finset.univ.image v) := by
    intro b hb
    have hs : b.val ∈ support c := by
      by_contra h
      exact hb (term_zero f hf h)
    obtain ⟨a, ha⟩ := hc b.val b.property hs
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, Subtype.ext ha⟩
  rw [value, finsum_eq_sum_of_support_subset _ h, Finset.sum_image hv.injOn]
  rfl

theorem value_eq_zero (c : (cochains E).E i) {x : X} (hx : x ∉ f '' support c) :
    value f hf c x = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun b => term_zero f hf (fun h => hx ⟨_,h,b.property⟩)

theorem value_d {c : (cochains E).E i} (hp : ProperSupport f c) (h : i+1=j) (x : X) :
    value f hf ((cochains E).d h c) x = (Zone.stalk ℚ x).d h (value f hf c x) := by
  rw [value, value, AddMonoidHom.map_finsum _ (term_finite f hf hp x)]
  exact finsum_congr fun b => by rw [term, term, Cx.Hom.comm, Cx.Hom.comm]

theorem value_add {c d : (cochains E).E i} (hc : ProperSupport f c)
    (hd : ProperSupport f d) (x : X) :
    value f hf (c+d) x = value f hf c x + value f hf d x := by
  simp only [value, term, map_add]
  exact finsum_add_distrib (term_finite f hf hc x) (term_finite f hf hd x)

end StackMHS.Betti.GermSum
