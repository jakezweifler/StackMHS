module

public import StackMHS.Duality.GermSumBasic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.DiscreteSubset

/-!
# Transport of singular germs along a local inverse

A local homeomorphism induces an isomorphism on singular cochain stalks.
Its inverse is characterized by pullback. This characterization works
for differentials and arbitrary commutative squares of continuous maps,
without coordinating choices of local sections.
-/

@[expose] public noncomputable section

open Set Filter Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.GermSum

variable {E X Y : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace Y]
    {i j : ℤ}

theorem stalkPull_comp (g : C(X,Y)) (f : C(E,X)) (e : E)
    (t : (Zone.stalk ℚ (g (f e))).E i) :
    (Zone.stalkPull (g.comp f) e).f i t =
      (Zone.stalkPull f e).f i ((Zone.stalkPull g (f e)).f i t) := by
  obtain ⟨c, rfl⟩ := eval_surjective _ t
  exact (eval_pull (g.comp f) c e).symm.trans (by
    rw [pull_comp_apply, eval_pull, eval_pull])

variable (f : C(E,X)) (hf : IsLocalHomeomorph f)
include hf

/-- Restrict to a chart on which f is an open embedding. -/
theorem stalkPull_bijective (e : E) :
    Function.Bijective ((Zone.stalkPull (A := ℚ) f e).f i) := by
  obtain ⟨U, hU, he, hi⟩ := hf.isLocallyInjective e
  let u : C(U,E) := ⟨Subtype.val, continuous_subtypeVal⟩
  let a : U := ⟨e,he⟩
  have hu : IsOpenEmbedding u := hU.isOpenEmbedding_subtypeVal
  have hfu : IsOpenEmbedding (f.comp u) :=
    (hf.comp hu.isLocalHomeomorph).isOpenEmbedding_of_injective
      (fun x y h => Subtype.ext (hi x.property y.property h))
  refine (Function.Bijective.of_comp_iff' (Zone.bijective_stalkPull u hu a) _).mp ?_
  have h : ((Zone.stalkPull (A := ℚ) u a).f i) ∘ ((Zone.stalkPull f e).f i) =
      (Zone.stalkPull (f.comp u) a).f i := funext fun t => (stalkPull_comp f u a t).symm
  rw [h]
  exact Zone.bijective_stalkPull _ hfu _

/-- Transport a singular cochain germ along an inverse branch at e. -/
def branch (e : E) {x : X} (h : f e = x) :
    Zone.stalk ℚ e ⟶ₖ Zone.stalk ℚ x := by
  subst x
  let p := Zone.stalkPull (A := ℚ) f e
  let u (i : ℤ) := AddEquiv.ofBijective (p.f i) (stalkPull_bijective f hf e)
  refine ⟨fun i => (u i).symm.toAddMonoidHom, ?_⟩
  intro i j h t
  apply (u j).injective
  change p.f j ((Zone.stalk ℚ (f e)).d h ((u i).symm t)) = u j ((u j).symm _)
  rw [← p.comm, AddEquiv.apply_symm_apply]
  change (Zone.stalk ℚ e).d h (u i ((u i).symm t)) = _
  rw [AddEquiv.apply_symm_apply]

@[simp] theorem branch_pull (e : E) {x : X} (h : f e = x) (c : (cochains X).E i) :
    (branch f hf e h).f i ((eval e).f i ((pull f).f i c)) = (eval x).f i c := by
  subst x
  rw [eval_pull]
  exact (AddEquiv.ofBijective _ (stalkPull_bijective (i := i) f hf e)).symm_apply_apply _

theorem branch_pull_of_eq (e : E) {x : X} (h : f e = x) (c : (cochains E).E i)
    (d : (cochains X).E i) (hd : (eval e).f i ((pull f).f i d) = (eval e).f i c) :
    (branch f hf e h).f i ((eval e).f i c) = (eval x).f i d := by
  rw [← hd, branch_pull]

/-- A local representative of the transported germ near the chosen lift. -/
theorem exists_pull (e : E) (c : (cochains E).E i) :
    ∃ d : (cochains X).E i, ∀ᶠ b in 𝓝 e,
      (eval b).f i ((pull f).f i d) = (eval b).f i c := by
  obtain ⟨t, ht⟩ := (stalkPull_bijective f hf e).2 ((eval e).f i c)
  obtain ⟨d, rfl⟩ := eval_surjective _ t
  exact ⟨d, eventually_eval_eq ((eval_pull f d e).trans ht)⟩

theorem support_pull_eq (c : (cochains X).E i) :
    support ((pull f).f i c) = f ⁻¹' support c := by
  refine (support_pull f c).antisymm ?_
  intro e
  contrapose
  simp only [mem_preimage, notMem_support]
  intro h
  rw [← branch_pull f hf e rfl c, h, map_zero]

end StackMHS.Betti.GermSum
