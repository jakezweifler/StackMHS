module

public import StackMHS.Betti.FiniteTransfer

/-!
# Joint injectivity of rational pullback for finite covering families

For each covering, pullback followed by normalized transfer projects
a cochain onto the union of components in the image. Thus a cohomology
class killed by a finite covering family can be represented by a cocycle
supported away from all the images, and must vanish.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteCover

section

variable {E X : Type} [TopologicalSpace E] [TopologicalSpace X] {p : C(E,X)}
    (hp : FiniteCover p)

theorem average_pull_of_mem {n : ℕ} (σ : C(simplex n,X))
    (h : σ (vertex 0) ∈ Set.range p) (c : C(simplex n,X) → ℚ) :
    average hp σ (fun u => c (p.comp u)) = c σ := by
  obtain ⟨y, hy⟩ := h
  have : Nonempty (Lift p σ) := ⟨(hp.evalEquiv σ (vertex 0)).symm ⟨y,hy⟩⟩
  have := hp.finite_lifts σ
  change mean (Lift p σ) (fun u => c (p.comp u.val)) = _
  exact (congrArg (mean (Lift p σ)) (funext fun u => congrArg c u.property)).trans
    (mean_const (Lift p σ) (c σ))

theorem average_pull_of_zero {n : ℕ} (σ : C(simplex n,X))
    (c : C(simplex n,X) → ℚ) (h : c σ = 0) :
    average hp σ (fun u => c (p.comp u)) = 0 := by
  have := hp.finite_lifts σ
  change mean (Lift p σ) (fun u => c (p.comp u.val)) = _
  exact (congrArg (mean (Lift p σ)) (show (fun u => c (p.comp u.val)) = 0 from
    funext fun u => (congrArg c u.property).trans h)).trans (map_zero _)

end

variable {I X : Type} [TopologicalSpace X] {E : I → Type} [∀ i, TopologicalSpace (E i)]
    (p : ∀ i, C(E i,X)) (hp : ∀ i, FiniteCover (p i)) {j : ℤ}

include hp

theorem exists_vanishing (x : cohom ℚ X j) (hx : ∀ i, pullH ℚ (p i) j x = 0)
    (t : Finset I) :
    ∃ y : (cochain ℚ X).E j, (cochain ℚ X).Cycle y ∧ (cochain ℚ X).cl y = x ∧
      ∀ (n : ℕ) (e : (n : ℤ) = j) (σ : C(simplex n,X)) (i : I),
        i ∈ t → σ (vertex 0) ∈ Set.range (p i) → eval n e y σ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy, hy'⟩ := (cochain ℚ X).cl_surj x
    exact ⟨y,hy,hy', by simp⟩
  | @insert a t _ ih =>
    obtain ⟨y, hy, hy', hv⟩ := ih
    let f := (hp a).transfer.comp (pull ℚ (p a))
    refine ⟨y - f.f j y, hy.sub (hy.map f), ?_, ?_⟩
    · have he : (pull ℚ (p a)).H j x = 0 := hx a
      rw [Cx.cl_sub hy (hy.map f), ← Cx.Hom.H_cl f hy, hy', Cx.Hom.comp_H,
        AddMonoidHom.comp_apply, he, map_zero, sub_zero]
    · intro n e σ i hi h
      rw [map_sub, Pi.sub_apply]
      change _ - (eval n e ((hp a).transfer.f j ((pull ℚ (p a)).f j y))) σ = 0
      rw [eval_transfer]
      have he : eval n e ((pull ℚ (p a)).f j y) = fun τ => eval n e y ((p a).comp τ) :=
        funext fun τ => eval_pull _ _ _ _
      rw [he]
      rcases Finset.mem_insert.mp hi with rfl | ht
      · rw [average_pull_of_mem _ _ h, sub_self]
      · have hz := hv n e σ i ht h
        rw [average_pull_of_zero _ _ _ hz, hz, sub_zero]

theorem joint_injective [Finite I] (hc : ∀ x, ∃ i, x ∈ Set.range (p i))
    (x : cohom ℚ X j) (hx : ∀ i, pullH ℚ (p i) j x = 0) : x = 0 := by
  let := Fintype.ofFinite I
  obtain ⟨y, _, rfl, hv⟩ := exists_vanishing p hp x hx Finset.univ
  suffices y = 0 by rw [this, Cx.cl_zero]
  cases j with
  | negSucc _ => exact Subsingleton.elim _ _
  | ofNat n =>
    refine eval_ext n rfl fun σ => ?_
    obtain ⟨i,hi⟩ := hc (σ (vertex 0))
    rw [hv n rfl σ i (Finset.mem_univ i) hi, map_zero]
    rfl

end StackMHS.Betti.FiniteCover
