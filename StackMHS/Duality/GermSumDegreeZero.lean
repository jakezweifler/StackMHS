module

public import StackMHS.Duality.GermSum
public import StackMHS.Betti.Singular.Point

/-!
# Rational functions as degree-zero germ cochains

Degree-zero cochains, modulo equality of germs, are precisely arbitrary
rational-valued functions. Their germ support is the closure of the
nonvanishing set, so the pointwise summation formula works without any
local constancy assumption.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {i : ℤ}

private theorem point_congr (a b : (cochain ℚ X).E 0) (x : X)
    (e : (Zone.germ x).f 0 a = (Zone.germ x).f 0 b) :
    evalZero a x = evalZero b x := by
  obtain ⟨U,hx,he⟩ := (Test.germ_eq (X := Test.all X)).mp e
  exact (Test.res_eq_iff (X := Test.all X) 0 rfl a b).mp he (point x) (fun _ => hx)

theorem toAll_zero_bijective (X : Type) [TopologicalSpace X] :
    Function.Bijective ((Zone.toAll ℚ X).f 0) := by
  refine ⟨fun a b h => evalZero.injective (funext fun x => ?_), Zone.toAll_surj⟩
  exact point_congr a b x (congrArg ((eval x).f 0) h)

/-- The degree-zero germ cochains are functions, even for non-discrete X. -/
def degreeZero (X : Type) [TopologicalSpace X] : (cochains X).E 0 ≃+ (X → ℚ) :=
  (AddEquiv.ofBijective _ (toAll_zero_bijective X)).symm.trans evalZero

def weight (w : X → ℚ) : (cochains X).E 0 := (degreeZero X).symm w

@[simp] theorem degreeZero_weight (w : X → ℚ) : degreeZero X (weight w) = w :=
  (degreeZero X).apply_symm_apply w

@[simp] theorem weight_degreeZero (c : (cochains X).E 0) : weight (degreeZero X c) = c :=
  (degreeZero X).symm_apply_apply c

@[simp] theorem degreeZero_toAll (c : (cochain ℚ X).E 0) :
    degreeZero X ((Zone.toAll ℚ X).f 0 c) = evalZero c :=
  congrArg evalZero ((AddEquiv.ofBijective _ (toAll_zero_bijective X)).symm_apply_apply c)

theorem weight_eq_toAll (w : X → ℚ) :
    weight w = (Zone.toAll ℚ X).f 0 (evalZero.symm w) := rfl

theorem degreeZero_congr (x : X) {c d : (cochains X).E 0}
    (h : (eval x).f 0 c = (eval x).f 0 d) : degreeZero X c x = degreeZero X d x := by
  obtain ⟨a,rfl⟩ := Zone.toAll_surj c
  obtain ⟨b,rfl⟩ := Zone.toAll_surj d
  rw [degreeZero_toAll, degreeZero_toAll]
  exact point_congr a b x h

theorem degreeZero_zero_of_notMem {c : (cochains X).E 0} {x : X} (hx : x ∉ support c) :
    degreeZero X c x = 0 := by
  rw [degreeZero_congr x (((notMem_support c x).mp hx).trans (map_zero _).symm), map_zero]
  rfl

theorem support_degreeZero (c : (cochains X).E 0) :
    support c = closure (Function.support (degreeZero X c)) := by
  refine Set.Subset.antisymm ?_ (closure_minimal ?_ (isClosed_support c))
  · intro x
    contrapose
    intro h
    obtain ⟨a,rfl⟩ := Zone.toAll_surj c
    rw [degreeZero_toAll] at h
    apply (notMem_support _ x).mpr
    let U : Opens (Test.all X) :=
      ⟨(closure (Function.support (evalZero a)))ᶜ, isClosed_closure.isOpen_compl⟩
    refine (Test.germ_zero (X := Test.all X)).mpr ⟨U, h, ?_⟩
    refine (Test.res_zero_iff (X := Test.all X) 0 rfl a).mpr fun s hs => ?_
    change C(simplex 0, X) at s
    have he : (evalZero a) (s (vertex 0)) = 0 :=
      not_not.mp fun hz => hs (vertex 0) (subset_closure hz)
    rw [evalZero_apply, point_eval] at he
    exact he
  · intro x hx
    by_contra h
    exact hx (degreeZero_zero_of_notMem h)

theorem support_weight (w : X → ℚ) : support (weight w) = closure (Function.support w) := by
  rw [support_degreeZero, degreeZero_weight]

theorem support_weight_subset {w : X → ℚ} {S : Set X} (hs : IsClosed S)
    (h : ∀ x ∉ S, w x = 0) : support (weight w) ⊆ S := by
  rw [support_weight]
  exact closure_minimal (fun x hx => by_contra fun hn => hx (h x hn)) hs

theorem degreeZero_pull (f : C(E,X)) (c : (cochains X).E 0) (e : E) :
    degreeZero E ((pull f).f 0 c) e = degreeZero X c (f e) := by
  obtain ⟨a,rfl⟩ := Zone.toAll_surj c
  change degreeZero E ((Zone.toAll ℚ E).f 0
    ((OAI.NumberTheory.Transcendence.Betti.pull ℚ f).f 0 a)) e = _
  rw [degreeZero_toAll,degreeZero_toAll,evalZero_pull]

@[simp] theorem pull_weight (f : C(E,X)) (w : X → ℚ) :
    (pull f).f 0 (weight w) = weight (w ∘ f) := by
  apply (degreeZero E).injective
  ext e
  rw [degreeZero_pull, degreeZero_weight, degreeZero_weight, Function.comp_apply]

variable (f : C(E,X)) (hf : IsLocalHomeomorph f) [T2Space E] [MetrizableSpace X]

/-- Local representatives over a list of lifts can be summed before taking their germs. -/
theorem eval_push_eq_sum {ι : Type} [Fintype ι] (c : (cochains E).E i)
    (hp : ProperSupport f c) (x : X) (u : ι → E)
    (hu : ∀ a, f (u a) = x) (hi : Function.Injective u)
    (hc : ∀ e, f e = x → e ∈ support c → e ∈ Set.range u)
    (d : ι → (cochains X).E i)
    (hd : ∀ a, (eval (u a)).f i ((pull f).f i (d a)) = (eval (u a)).f i c) :
    (eval x).f i (push f hf c hp) = (eval x).f i (∑ a, d a) := by
  rw [eval_push, value_eq_sum _ _ _ _ u hu hi hc, map_sum]
  exact Finset.sum_congr rfl fun a _ => branch_pull_of_eq _ _ _ _ _ _ (hd a)

theorem degreeZero_push (c : (cochains E).E 0) (hp : ProperSupport f c) (x : X) :
    degreeZero X (push f hf c hp) x = ∑ᶠ b : fiber f x, degreeZero E c b.val := by
  classical
  let ι := lifts f (support c) x
  have : Finite ι := finite_lifts f hf hp x
  let _ : Fintype ι := Fintype.ofFinite ι
  let v : ι → fiber f x := fun a => ⟨a.val,a.property.1⟩
  have hv : Function.Injective v := fun _ _ h => Subtype.ext (congrArg (fun b : fiber f x => b.val) h)
  have h : Function.support (fun b : fiber f x => degreeZero E c b.val) ⊆
      ↑(Finset.univ.image v) := by
    intro b hb
    have hs : b.val ∈ support c := by
      by_contra hn
      exact hb (degreeZero_zero_of_notMem hn)
    exact Finset.mem_image.mpr ⟨⟨b.val,b.property,hs⟩, Finset.mem_univ _, rfl⟩
  choose d hd using fun a : ι => exists_pull f hf a.val c
  have he := eval_push_eq_sum f hf c hp x (fun a : ι => a.val) (fun a => a.property.1)
    Subtype.val_injective (fun e h k => ⟨⟨e,h,k⟩,rfl⟩) d (fun a => (hd a).self_of_nhds)
  rw [degreeZero_congr x he, map_sum, Finset.sum_apply, finsum_eq_sum_of_support_subset _ h,
    Finset.sum_image hv.injOn]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact (congrArg (degreeZero X (d a)) a.property.1.symm).trans
    ((degreeZero_pull f (d a) a.val).symm.trans (degreeZero_congr a.val (hd a).self_of_nhds))

end StackMHS.Betti.GermSum
