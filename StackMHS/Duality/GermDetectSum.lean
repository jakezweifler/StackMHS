module

public import StackMHS.Duality.OpenPDTraceMaps

/-!
# A finite set of local contributions to the trace

Use a common analytic chart to move a cocycle supported at one point.
The integral on a finite support is the sum of the local contributions.
The chart need not extend over the compactification.
-/

@[expose] public noncomputable section

open Set Function Topology TopologicalSpace
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti OAI.NumberTheory.Transcendence.Analytic

namespace StackMHS.Betti.GermSum.Detect

open Slice OpenPD

variable {V W O : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace O]
    {i : ℤ}

theorem compact_injective (V : Type) [TopologicalSpace V] (i : ℤ) : Injective ((val V).f i) :=
  (compactSupport V).val_injective

theorem push_germ [T2Space O] [MetrizableSpace W] (f : C(O,W)) (hf : IsOpenEmbedding f)
    (o : O) (u : (compact O).E i) :
    (eval (f o)).f i ((val W).f i ((compactPush f hf.isLocalHomeomorph).f i u)) =
      (branch f hf.isLocalHomeomorph o rfl).f i ((eval o).f i ((val O).f i u)) := by
  conv => rhs; rw [← pull_compactPush f hf u, branch_pull]

theorem push_support [T2Space O] [MetrizableSpace W] (f : C(O,W)) (hf : IsOpenEmbedding f)
    {o : O} (u : (compact O).E i) (hu : support ((val O).f i u) ⊆ {o}) :
    support ((val W).f i ((compactPush f hf.isLocalHomeomorph).f i u)) ⊆ {f o} := by
  refine (support_push f hf.isLocalHomeomorph _ (properSupport_of_compact f (compact_val u))).trans ?_
  rintro _ ⟨a,ha,rfl⟩
  exact congrArg f (show a = o from hu ha)

theorem local_lift (g : C(O,V)) (hg : IsOpenEmbedding g)
    (o : O) (w : (compact V).E i) (hw : (compact V).Cycle w)
    (hs : support ((val V).f i w) ⊆ {g o}) :
    ∃ u : (compact O).E i, (compact O).Cycle u ∧ support ((val O).f i u) ⊆ {o} ∧
      (val O).f i u = (pull g).f i ((val V).f i w) := by
  let a := (pull g).f i ((val V).f i w)
  have h : support a ⊆ {o} := fun p hp => hg.injective (hs (support_pull g _ hp))
  let u := (compactSupport O).sub a
    ((isCompact_singleton (x := o)).of_isClosed_subset (isClosed_support a) h)
  refine ⟨u, ?_, h, rfl⟩
  apply compact_injective O (i+1)
  rw [← (val O).comm, map_zero]
  exact (hw.map (val V)).map (pull g)

variable {X D U Y B Z : Type}
    [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
    [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace Z]
    [Plots U] [Plots Z] [Plots V] [Plots W] [Plots O]
    {b : C(D,X)} {j : C(U,X)} {b' : C(B,Y)} {j' : C(Z,Y)} {d : ℕ}
    (p : CompactPair b j d) (a : C(V,U)) (ha : IsOpenEmbedding a)
    (q : CompactPair b' j' d) (l : C(W,Z)) (hl : IsOpenEmbedding l)

/-- Compare local integrals on two spaces sharing an open coordinate neighborhood.
Only the first cocycle is assumed supported at a singleton. -/
theorem local_contribution (aa : ∀ v, HolIsoAt a v) (al : ∀ y, HolIsoAt l y)
    (f : C(O,W)) (hf : IsOpenEmbedding f) (af : ∀ c, HolIsoAt f c)
    (g : C(O,V)) (hg : IsOpenEmbedding g) (ag : ∀ c, HolIsoAt g c)
    (o : O) (w : (compact V).E (2*d)) (hw : (compact V).Cycle w)
    (hs : support ((val V).f _ w) ⊆ {g o}) (z : (compact W).E (2*d))
    (eq : (pull f).f _ ((val W).f _ z) = (pull g).f _ ((val V).f _ w)) :
    ∃ u : (compact W).E (2*d), (compact W).Cycle u ∧ support ((val W).f _ u) ⊆ {f o} ∧
      (eval (f o)).f _ ((val W).f _ u) = (eval (f o)).f _ ((val W).f _ z) ∧
      compactTrace q l hl ((compact W).cl u) = compactTrace p a ha ((compact V).cl w) := by
  have := (p.regular_open.of_isOpenEmbedding ha).metrizable
  have := (q.regular_open.of_isOpenEmbedding hl).metrizable
  have := (q.regular_open.of_isOpenEmbedding (hl.comp hf)).t2
  obtain ⟨v,hv,sv,ev⟩ := local_lift g hg o w hw hs
  have hvw : (compactPush g hg.isLocalHomeomorph).f _ v = w := by
    apply compact_injective V _
    apply GermSum.ext
    intro y
    by_cases e : y = g o
    · subst y
      rw [push_germ g hg o v,ev,branch_pull]
    · exact ((notMem_support _ _).mp fun hy => e (push_support g hg v sv hy)).trans
        ((notMem_support _ _).mp fun hy => e (hs hy)).symm
  refine ⟨_,hv.map (compactPush f hf.isLocalHomeomorph),push_support f hf v sv,?_,?_⟩
  · rw [push_germ f hf o v,ev,← eq,branch_pull]
  · have h : ∀ c, HolIsoAt (l.comp f) c := fun c => (al _).comp (f := f) (af c)
    rw [← Cx.Hom.H_cl _ hv,compactTrace_push q (l.comp f) (hl.comp hf) q l hl h al f hf af,
      ← compactTrace_push q (l.comp f) (hl.comp hf) p a ha h aa g hg ag,
      Cx.Hom.H_cl _ hv,hvw]

omit [Plots W] in
theorem sum_contributions {E : Set W} (hE : E.Finite)
    (τ : Module.Dual ℚ ((compact W).H i)) (r : ℚ)
    (z : (compact W).E i) (hz : (compact W).Cycle z)
    (sz : support ((val W).f _ z) ⊆ E)
    (ht : ∀ y ∈ E, ∃ u : (compact W).E i, (compact W).Cycle u ∧
      support ((val W).f _ u) ⊆ {y} ∧
      (eval y).f _ ((val W).f _ u) = (eval y).f _ ((val W).f _ z) ∧
      τ ((compact W).cl u) = r) :
    τ ((compact W).cl z) = (Nat.card E : ℚ) * r := by
  classical
  let _ := hE.fintype
  choose u hu su eu tu using (fun y : E => ht y y.2)
  have e : z = ∑ y, u y := by
    apply compact_injective W _
    apply GermSum.ext
    intro y
    rw [map_sum,map_sum]
    by_cases hy : y ∈ E
    · let b : E := ⟨y,hy⟩
      rw [Fintype.sum_eq_single b]
      · exact (eu b).symm
      · intro t ht
        exact (notMem_support _ _).mp fun h => ht (Subtype.ext (show y = t.val from su t h).symm)
    · rw [(notMem_support _ _).mp (fun h => hy (sz h))]
      exact (Finset.sum_eq_zero fun t _ => (notMem_support _ _).mp fun h =>
        hy ((show y = t.val from su t h).symm ▸ t.property)).symm
  rw [← Cx.dual.lift_cl τ hz,e,map_sum]
  simp only [Cx.dual.lift_cl _ (hu _),tu,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card]

end StackMHS.Betti.GermSum.Detect
