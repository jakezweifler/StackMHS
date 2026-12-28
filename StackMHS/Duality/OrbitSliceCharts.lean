module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Disjoint local bisections over a proper orbit relation

The isotropy at a point is discrete by étaleness and compact by
properness of the joint endpoint map. Separate its finitely many
arrows by disjoint bisections. After shrinking the object neighborhood,
these contain every arrow with both endpoints in the neighborhood.
The individual bisections need not yet preserve that neighborhood.
-/

@[expose] public noncomputable section

open Set Topology

namespace StackMHS.Betti.OrbitSlice

variable {X R Γ : Type*} [TopologicalSpace X] [TopologicalSpace R]
  {s t : R → X} {x : X} {j : Γ → R}

/-- An endpoint map proper only jointly still has finite isotropy. -/
theorem finite_isotropy (hs : IsLocalHomeomorph s)
    (hp : IsProperMap (fun r => (s r, t r))) (x : X) :
    {r | s r = x ∧ t r = x}.Finite := by
  have h : IsCompact {r | s r = x ∧ t r = x} := by
    have e : {r | s r = x ∧ t r = x} = (fun r => (s r, t r)) ⁻¹' {(x,x)} := by
      ext r
      simp
    rw [e]
    exact hp.isCompact_preimage isCompact_singleton
  refine h.finite (.of_openPartialHomeomorph s (x := x) (fun _ hr => hr.1) ?_)
  intro r _
  obtain ⟨φ, hφ, he⟩ := hs r
  exact ⟨φ, hφ, he.symm⟩

/-- A finite labelling follows from the actual isotropy, even for an infinite source fibre. -/
theorem finite_labels (hs : IsLocalHomeomorph s)
    (hp : IsProperMap (fun r => (s r, t r))) (hj : Function.Injective j)
    (h : range j = {r | s r = x ∧ t r = x}) : Finite Γ := by
  have hf : (range j).Finite := h.symm ▸ finite_isotropy hs hp x
  have := hf.to_subtype
  exact Finite.of_injective (fun i => (⟨j i, mem_range_self i⟩ : range j))
    (fun _ _ e => hj (congrArg Subtype.val e))

/-- Local inverse branches of the source, with domains in the arrow
space chosen small enough to be disjoint and injective on targets too. -/
structure Bisections (s t : R → X) (x : X) (j : Γ → R) where
  domain : Set X
  isOpen : IsOpen domain
  mem : x ∈ domain
  chart : Γ → Set R
  open_chart (g : Γ) : IsOpen (chart g)
  center (g : Γ) : j g ∈ chart g
  disjoint : Pairwise (fun g h => Disjoint (chart g) (chart h))
  source_inj (g : Γ) : InjOn s (chart g)
  target_inj (g : Γ) : InjOn t (chart g)
  covers (r : R) : s r ∈ domain → t r ∈ domain → ∃ g, r ∈ chart g
  lift : Γ → X → R
  continuous (g : Γ) : ContinuousOn (lift g) domain
  inside (g : Γ) {y : X} : y ∈ domain → lift g y ∈ chart g
  source (g : Γ) {y : X} : y ∈ domain → s (lift g y) = y

/-- Finiteness and closedness of the joint endpoint map near the
diagonal suffice to capture all arrows by disjoint bisections. -/
theorem exists_bisections [T2Space R] (hs : IsLocalHomeomorph s)
    (ht : IsLocalHomeomorph t) (hp : IsProperMap (fun r => (s r, t r)))
    (hj : Function.Injective j) (h : range j = {r | s r = x ∧ t r = x}) :
    Nonempty (Bisections s t x j) := by
  have : Finite Γ := finite_labels hs hp hj h
  obtain ⟨V, hV, hd⟩ := (finite_range j).t2_separation
  choose φ hφ he using fun g => hs (j g)
  choose ψ hψ hf using fun g => ht (j g)
  let W (g : Γ) := V (j g) ∩ (φ g).source ∩ (ψ g).source
  have ho (g : Γ) : IsOpen (W g) :=
    ((hV _).2.inter (φ g).open_source).inter (ψ g).open_source
  have hw (g : Γ) : j g ∈ W g := ⟨⟨(hV _).1, hφ g⟩, hψ g⟩
  have hc := hp.isClosedMap _ (isOpen_iUnion ho).isClosed_compl
  have hx : (x, x) ∈ ((fun r => (s r, t r)) '' (⋃ g, W g)ᶜ)ᶜ := by
    rintro ⟨r, hr, he⟩
    obtain ⟨g, rfl⟩ := (show r ∈ range j from h.symm ▸ Prod.mk.inj he)
    exact hr (mem_iUnion_of_mem g (hw g))
  obtain ⟨U, U', hu, hu', hx₀, hx₁, hsub⟩ := isOpen_prod_iff.mp hc.isOpen_compl x x hx
  let D := (U ∩ U') ∩ ⋂ g, s '' W g
  have hD {y : X} (hy : y ∈ D) (g : Γ) : y ∈ s '' W g := mem_iInter.mp hy.2 g
  have hin (g : Γ) {y : X} (hy : y ∈ D) : (φ g).symm y ∈ W g := by
    obtain ⟨r, hr, rfl⟩ := hD hy g
    rw [he g, (φ g).left_inv hr.1.2]
    exact hr
  refine ⟨⟨D, (hu.inter hu').inter (isOpen_iInter_of_finite fun g => hs.isOpenMap _ (ho g)),
    ⟨⟨hx₀, hx₁⟩, mem_iInter.mpr fun g => ?_⟩, W, ho, hw, ?_, ?_, ?_, ?_,
    fun g => (φ g).symm, ?_, hin, ?_⟩⟩
  · have hg : s (j g) = x ∧ t (j g) = x := h.subset (mem_range_self g)
    exact ⟨j g, hw g, hg.1⟩
  · intro g k hg
    exact (hd (mem_range_self g) (mem_range_self k) (hj.ne hg)).mono
      (fun _ h => h.1.1) (fun _ h => h.1.1)
  · intro g
    rw [he g]
    exact (φ g).injOn.mono (fun _ h => h.1.2)
  · intro g
    rw [hf g]
    exact (ψ g).injOn.mono (fun _ h => h.2)
  · intro r hr hr'
    by_contra hn
    exact hsub (a := (s r, t r)) ⟨hr.1.1, hr'.1.2⟩
      ⟨r, fun hm => hn (mem_iUnion.mp hm), rfl⟩
  · intro g
    apply (φ g).continuousOn_symm.mono
    intro y hy
    obtain ⟨r, hr, rfl⟩ := hD hy g
    rw [he g]
    exact (φ g).map_source hr.1.2
  · intro g y hy
    obtain ⟨r, hr, rfl⟩ := hD hy g
    rw [he g, (φ g).left_inv hr.1.2]

end StackMHS.Betti.OrbitSlice
