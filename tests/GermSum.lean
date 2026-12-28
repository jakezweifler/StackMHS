module

import StackMHS.Duality.GermSumComposition
import StackMHS.Duality.GermSumCup
import StackMHS.Duality.GermSumBaseChange

open StackMHS.Betti.GermSum Topology TopologicalSpace

#check push
#check eval_push
#check value_eq_sum
#check push_d
#check pull_push
#check push_comp
#check degreeZero_push
#check push_product
#check compact_push

#print axioms StackMHS.Betti.GermSum.exists_of_local
#print axioms StackMHS.Betti.GermSum.stalkPull_bijective
#print axioms StackMHS.Betti.GermSum.branch_pull
#print axioms StackMHS.Betti.GermSum.support_pull_eq
#print axioms StackMHS.Betti.GermSum.finite_lifts
#print axioms StackMHS.Betti.GermSum.value_eq_sum
#print axioms StackMHS.Betti.GermSum.local_lifts
#print axioms StackMHS.Betti.GermSum.value_local
#print axioms StackMHS.Betti.GermSum.eval_push
#print axioms StackMHS.Betti.GermSum.support_push
#print axioms StackMHS.Betti.GermSum.push_d
#print axioms StackMHS.Betti.GermSum.push_add
#print axioms StackMHS.Betti.GermSum.compact_push
#print axioms StackMHS.Betti.GermSum.proper_baseChange
#print axioms StackMHS.Betti.GermSum.pull_push
#print axioms StackMHS.Betti.GermSum.support_weight
#print axioms StackMHS.Betti.GermSum.pull_weight
#print axioms StackMHS.Betti.GermSum.degreeZero_push
#print axioms StackMHS.Betti.GermSum.eval_zero_cup
#print axioms StackMHS.Betti.GermSum.degreeZero_act
#print axioms StackMHS.Betti.GermSum.act_assoc
#print axioms StackMHS.Betti.GermSum.push_product
#print axioms StackMHS.Betti.GermSum.push_act
#print axioms StackMHS.Betti.GermSum.push_id
#print axioms StackMHS.Betti.GermSum.push_comp

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] [T2Space E] [MetrizableSpace X]
    (f : C(E,X)) (hf : IsLocalHomeomorph f) {i : ℤ}

/-- A cutoff with total weight one gives a right inverse to pullback followed by summation. -/
example (c : (cochains E).E 0) (hp : ProperSupport f c)
    (hn : ∀ x, ∑ᶠ e : fiber f x, degreeZero E c e.val = 1) (u : (cochains X).E i) :
    push f hf (act c ((pull f).f i u)) (properSupport_of_subset f hp (support_act _ _)) = u := by
  have h : push f hf c hp = weight (fun _ : X => 1) := by
    apply (degreeZero X).injective
    rw [degreeZero_weight]
    exact funext fun x => (degreeZero_push _ _ _ _ _).trans (hn x)
  rw [push_act f hf c hp, h, act_one]

/-- An open chart extends by zero at points outside its image. -/
example (ho : IsOpenEmbedding f) (c : (cochains E).E i) (hc : IsCompact (support c)) (x : X)
    (hx : x ∉ Set.range f) :
    (eval x).f i (push f ho.isLocalHomeomorph c (properSupport_of_compact f hc)) = 0 := by
  rw [eval_push]
  exact value_eq_zero _ _ _ (fun h => hx (Set.image_subset_range _ _ h))
