module

public import StackMHS.Duality.GermSumDegreeZero
public import StackMHS.Betti.Singular.ZoneCup

/-!
# Projection formula on germ cochains

The Alexander–Whitney product is local on both arguments. On a list
of local representatives the projection formula follows from ordinary
naturality and distributivity. The specialization to a function acts
by evaluating it at the zeroth vertex of each singular simplex.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {i j k : ℤ}

abbrev product (X : Type) [TopologicalSpace X] :
    Cx.Pairing (cochains X) (cochains X) (cochains X) :=
  Zone.cupZ ℚ (Zone.one_mul_le 1)

theorem eval_product_congr (x : X) (h : i+j=k) {c c' : (cochains X).E i}
    {d d' : (cochains X).E j} (hc : (eval x).f i c = (eval x).f i c')
    (hd : (eval x).f j d = (eval x).f j d') :
    (eval x).f k ((product X).f h c d) = (eval x).f k ((product X).f h c' d') := by
  obtain ⟨a,ha,rfl⟩ := Zone.elt_surj c
  obtain ⟨a',ha',rfl⟩ := Zone.elt_surj c'
  obtain ⟨b,hb,rfl⟩ := Zone.elt_surj d
  obtain ⟨b',hb',rfl⟩ := Zone.elt_surj d'
  rw [product, Zone.cupZ_elt, Zone.cupZ_elt]
  exact (Zone.cup_local h).germ_congr hc hd

theorem support_product (h : i+j=k) (c : (cochains X).E i) (d : (cochains X).E j) :
    support ((product X).f h c d) ⊆ support c ∩ support d := by
  intro x
  contrapose
  rw [notMem_support, mem_inter_iff, not_and_or, notMem_support, notMem_support]
  intro hn
  obtain ⟨a,ha,rfl⟩ := Zone.elt_surj c
  obtain ⟨b,hb,rfl⟩ := Zone.elt_surj d
  rw [product, Zone.cupZ_elt]
  exact Zone.cup_local h x a b hn

theorem pull_product (f : C(E,X)) (h : i+j=k) (c : (cochains X).E i) (d : (cochains X).E j) :
    (pull f).f k ((product X).f h c d) =
      (product E).f h ((pull f).f i c) ((pull f).f j d) :=
  Zone.cupZ_pull (Zone.one_mul_le 1) (Zone.one_mul_le 1) f
    (Zone.preOne f) (Zone.preOne f) (Zone.preOne f) h c d

/-- Multiply by a rational zero-cochain on the left. -/
abbrev act (c : (cochains X).E 0) (u : (cochains X).E i) :=
  (product X).f (zero_add i) c u

theorem support_act (c : (cochains X).E 0) (u : (cochains X).E i) :
    support (act c u) ⊆ support c :=
  (support_product _ c u).trans inter_subset_left

theorem support_act_right (c : (cochains X).E 0) (u : (cochains X).E i) :
    support (act c u) ⊆ support u :=
  (support_product _ c u).trans inter_subset_right

theorem pull_act (f : C(E,X)) (c : (cochains X).E 0) (u : (cochains X).E i) :
    (pull f).f i (act c u) = act ((pull f).f 0 c) ((pull f).f i u) :=
  pull_product f _ c u

@[simp] theorem act_one (u : (cochains X).E i) :
    act (weight (fun _ : X => 1)) u = u := by
  have he : weight (fun _ : X => 1) = (Zone.toAll ℚ X).f 0 (aug X 1) := by
    apply (degreeZero X).injective
    rw [degreeZero_weight, degreeZero_toAll]
    rfl
  rw [he]
  exact Zone.cupZ_unit u

theorem act_add (c : (cochains X).E 0) (u v : (cochains X).E i) :
    act c (u+v) = act c u + act c v :=
  map_add _ _ _

theorem add_act (c d : (cochains X).E 0) (u : (cochains X).E i) :
    act (c+d) u = act c u + act d u :=
  map_add (((product X).f (zero_add i)).flip u) _ _

theorem act_assoc (c d : (cochains X).E 0) (u : (cochains X).E i) :
    act c (act d u) = act (act c d) u :=
  (Zone.cupZ_assoc (Zone.one_mul_le 1) (Zone.one_mul_le 1)
    (Zone.one_mul_le 1) (Zone.one_mul_le 1) (zero_add 0) (zero_add i) (zero_add i) c d u).symm

theorem act_toAll (c : (cochain ℚ X).E 0) (u : (cochain ℚ X).E i) :
    act ((Zone.toAll ℚ X).f 0 c) ((Zone.toAll ℚ X).f i u) =
      (Zone.toAll ℚ X).f i ((cupMul X ℚ).f (zero_add i) c u) :=
  (Zone.cupZ_toAll _ c u).symm

theorem eval_zero_cup (n : ℕ) (c : (cochain ℚ X).E 0) (u : (cochain ℚ X).E n)
    (s : C(simplex n,X)) :
    OAI.NumberTheory.Transcendence.Betti.eval n rfl
      ((cupMul X ℚ).f (zero_add (n : ℤ)) c u) s =
        evalZero c (s (vertex 0)) * OAI.NumberTheory.Transcendence.Betti.eval n rfl u s := by
  rw [cupMul, eval_cup _ _ rfl rfl (Nat.zero_add n), SC.back_begin]
  have hf : s.comp (simplexMap (SC.front (Nat.zero_add n))) = point (s (vertex 0)) := by
    rw [← point_eval (s.comp _) (vertex 0), ContinuousMap.comp_apply, simplexMap_vertex]
    rfl
  rw [hf]
  change evalZero c (s (vertex 0)) * OAI.NumberTheory.Transcendence.Betti.eval n rfl u
    (s.comp (simplexMap id)) = _
  rw [simplexMap_id]
  rfl

theorem degreeZero_act (c d : (cochains X).E 0) (x : X) :
    degreeZero X (act c d) x = degreeZero X c x * degreeZero X d x := by
  obtain ⟨a,rfl⟩ := Zone.toAll_surj c
  obtain ⟨b,rfl⟩ := Zone.toAll_surj d
  rw [act_toAll, degreeZero_toAll, degreeZero_toAll, degreeZero_toAll]
  exact eval_zero_cup 0 a b (point x)

variable (f : C(E,X)) (hf : IsLocalHomeomorph f) [T2Space E] [MetrizableSpace X]

/-- Projection formula with a properly supported first factor. -/
theorem push_product (h : i+j=k) (c : (cochains E).E i) (hp : ProperSupport f c)
    (u : (cochains X).E j) :
    push f hf ((product E).f h c ((pull f).f j u))
      (properSupport_of_subset f hp ((support_product _ _ _).trans inter_subset_left)) =
      (product X).f h (push f hf c hp) u := by
  apply ext
  intro x
  let ι := lifts f (support c) x
  have : Finite ι := finite_lifts f hf hp x
  let _ : Fintype ι := Fintype.ofFinite ι
  choose d hd using fun a : ι => exists_pull f hf a.val c
  have he := eval_push_eq_sum f hf c hp x (fun a : ι => a.val) (fun a => a.property.1)
    Subtype.val_injective (fun e h k => ⟨⟨e,h,k⟩,rfl⟩) d (fun a => (hd a).self_of_nhds)
  refine (eval_push_eq_sum f hf _ _ x (fun a : ι => a.val) (fun a => a.property.1)
    Subtype.val_injective (fun e h' k' => ⟨⟨e,h',(support_product h _ _ k').1⟩,rfl⟩)
    (fun a => (product X).f h (d a) u) ?_).trans ?_
  · intro a
    rw [pull_product]
    exact eval_product_congr _ _ (hd a).self_of_nhds rfl
  · rw [← show (product X).f h (∑ a, d a) u = ∑ a, (product X).f h (d a) u from
      map_sum (((product X).f h).flip u) _ _]
    exact eval_product_congr _ _ he.symm rfl

theorem push_act (c : (cochains E).E 0) (hp : ProperSupport f c) (u : (cochains X).E i) :
    push f hf (act c ((pull f).f i u)) (properSupport_of_subset f hp (support_act _ _)) =
      act (push f hf c hp) u :=
  push_product f hf _ c hp u

end StackMHS.Betti.GermSum
