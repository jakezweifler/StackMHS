module

public import StackMHS.Duality.GermSumDegreeZero
public import StackMHS.Duality.GermSumBaseChange

/-!
# A compactly supported rational cutoff before normalization

The indicator of a compact set meeting all orbits is a singular cochain
of degree zero. Pull it to the arrows along the target, then sum along
the source. Only the **joint** map of source and target must be proper.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] (s t : C(E,X))

/-- Pulling back a compact support by the target gives a proper support
over the source, even when neither individual map is proper. -/
theorem properSupport_joint [T2Space X] (h : IsProperMap (fun e => (s e, t e)))
    {i : ℤ} {c : (cochains X).E i} (hc : IsCompact (support c)) :
    ProperSupport s ((pull t).f i c) := by
  let K := support c
  have : CompactSpace K := isCompact_iff_compactSpace.mp hc
  let f : (t ⁻¹' K) → X × K := fun e => (s e, ⟨t e, e.property⟩)
  let g : X × K → X × X := fun x => (x.1, x.2.val)
  have hf : IsProperMap f := by
    apply isProperMap_of_comp_of_t2 (g := g)
    · exact (s.continuous.comp continuous_subtypeVal).prodMk
        ((t.continuous.comp continuous_subtypeVal).subtype_mk _)
    · exact continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    · exact h.restrict (hc.isClosed.preimage t.continuous)
  exact properSupport_of_subset s (S := t ⁻¹' K)
    (isProperMap_fst_of_compactSpace.comp hf) (support_pull t c)

/-- A degree-zero cochain positive on at least one lift of each point
has strictly positive pushforward if it is everywhere nonnegative. -/
theorem push_pos [T2Space E] [MetrizableSpace X] (hs : IsLocalHomeomorph s)
    (c : (cochains E).E 0) (hp : ProperSupport s c)
    (hn : ∀ e, 0 ≤ degreeZero E c e) (x : X)
    (hx : ∃ e, s e = x ∧ 0 < degreeZero E c e) :
    0 < degreeZero X (push s hs c hp) x := by
  rw [degreeZero_push]
  obtain ⟨e, he, h⟩ := hx
  have := finite_lifts s hs hp x
  let p : lifts s (support c) x → fiber s x := fun a => ⟨a.val,a.property.1⟩
  have hf : Function.HasFiniteSupport (fun b : fiber s x => degreeZero E c b.val) := by
    apply (Set.finite_range p).subset
    intro b hb
    have hb' : b.val ∈ support c := by
      by_contra h'
      exact hb (degreeZero_zero_of_notMem h')
    exact ⟨⟨b.val,b.property,hb'⟩,rfl⟩
  exact h.trans_le (single_le_finsum (⟨e,he⟩ : fiber s x) hf fun b => hn b.val)

theorem exists_positive_weight [T2Space E] [MetrizableSpace X] (hs : IsLocalHomeomorph s)
    (h : IsProperMap (fun e => (s e, t e))) (K : Set X) (hk : IsCompact K)
    (hit : ∀ x, ∃ e, s e = x ∧ t e ∈ K) :
    ∃ c : (cochains X).E 0, ∃ hp : ProperSupport s ((pull t).f 0 c),
      ∀ x, 0 < degreeZero X (push s hs _ hp) x := by
  classical
  let w : X → ℚ := fun y => if y ∈ K then 1 else 0
  have hc : IsCompact (support (weight w)) :=
    hk.of_isClosed_subset (isClosed_support _)
      (support_weight_subset hk.isClosed fun y hy => ite_eq_right hy)
  refine ⟨weight w, properSupport_joint s t h hc, fun x => push_pos s hs _ _ ?_ x ?_⟩
  · intro e
    rw [degreeZero_pull, degreeZero_weight]
    unfold w
    split <;> norm_num
  · obtain ⟨e, he, he'⟩ := hit x
    exact ⟨e, he, by rw [degreeZero_pull, degreeZero_weight]; simp [w, he']⟩

end StackMHS.Betti.GermSum
