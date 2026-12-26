module

public import StackMHS.Betti.FiniteTransferRelative

/-!
# Joint injectivity for pairs

Remove the components in the image of one cover at a time, simultaneously
in the two summands of the mapping fiber. This gives a zero representative
of any relative class killed by the whole family.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteCover

variable {X E D : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace D]
    {j : ℤ} {p : C(E,X)} (hp : FiniteCover p)

/-- The cochain is zero over the components in the image of the map. -/
def VanishesOn (p : C(E,X)) (x : (cochain ℚ X).E j) : Prop :=
  ∀ (n : ℕ) (h : (n : ℤ) = j) (σ : C(simplex n,X)),
    σ (vertex 0) ∈ Set.range p → eval n h x σ = 0

abbrev remove (hp : FiniteCover p) (x : (cochain ℚ X).E j) :=
  x - hp.transfer.f j ((pull ℚ p).f j x)

theorem remove_self (x : (cochain ℚ X).E j) : VanishesOn p (remove hp x) := by
  intro n h σ hm
  rw [remove, map_sub, Pi.sub_apply, eval_transfer]
  have e : eval n h ((pull ℚ p).f j x) = fun τ => eval n h x (p.comp τ) :=
    funext fun _ => eval_pull _ _ _ _
  rw [e, average_pull_of_mem _ _ hm, sub_self]

theorem remove_other {q : C(D,X)} {x : (cochain ℚ X).E j} (hx : VanishesOn q x) :
    VanishesOn q (remove hp x) := by
  intro n h σ hm
  rw [remove, map_sub, Pi.sub_apply, eval_transfer]
  have e : eval n h ((pull ℚ p).f j x) = fun τ => eval n h x (p.comp τ) :=
    funext fun _ => eval_pull _ _ _ _
  have hz := hx n h σ hm
  rw [e, average_pull_of_zero _ _ _ hz, hz, sub_zero]

theorem eq_zero_of_vanishes {I : Type} {A : I → Type} [∀ i, TopologicalSpace (A i)]
    (f : ∀ i, C(A i,X)) (hc : ∀ x, ∃ i, x ∈ Set.range (f i))
    {x : (cochain ℚ X).E j} (hx : ∀ i, VanishesOn (f i) x) : x = 0 := by
  cases j with
  | negSucc _ => exact Subsingleton.elim _ _
  | ofNat n =>
    refine eval_ext n rfl fun σ => ?_
    obtain ⟨i,hi⟩ := hc (σ (vertex 0))
    rw [hx i n rfl σ hi, map_zero]
    rfl

end StackMHS.Betti.FiniteCover

namespace StackMHS.Betti.FiniteTransfer

open FiniteCover

variable {S : Scheme.{0}} (s : S.pt ℂ) {D X : SFT S} {u : D ⟶ X}
    {I : Type} {A E : I → SFT S} {p : ∀ i, E i ⟶ X} {q : ∀ i, A i ⟶ D}
    {v : ∀ i, A i ⟶ E i} [∀ i, IsProper (p i).hom] [∀ i, Etale (p i).hom]
    (sq : ∀ i, IsPullback (v i) (q i) (p i) u) {j : ℤ}

/-- Represent a class killed by every pullback by a cocycle vanishing
over the images of a given finite subfamily. -/
theorem relative_vanishing (x : relCohom ℚ (u.an s) j)
    (hx : ∀ i, pullPairH s (sq i).w j x = 0) (t : Finset I) :
    ∃ y : (relCochain ℚ (u.an s)).E j,
      (relCochain ℚ (u.an s)).Cycle y ∧ (relCochain ℚ (u.an s)).cl y = x ∧
      ∀ i ∈ t, VanishesOn ((p i).an s) (Cx.fiber.fst y) ∧
        VanishesOn ((q i).an s) (Cx.fiber.snd y) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨y, hy, hy'⟩ := (relCochain ℚ (u.an s)).cl_surj x
    exact ⟨y,hy,hy', by simp⟩
  | @insert a t _ ih =>
    obtain ⟨y, hy, hy', hv⟩ := ih
    have := proper_of_cart (sq a)
    have := etale_of_cart (sq a)
    let f := (relative s (sq a)).comp (pullPair s (sq a).w)
    refine ⟨y - f.f j y, hy.sub (hy.map f), ?_, ?_⟩
    · have he : (pullPair s (sq a).w).H j x = 0 := hx a
      rw [Cx.cl_sub hy (hy.map f), ← Cx.Hom.H_cl f hy, hy', Cx.Hom.comp_H,
        AddMonoidHom.comp_apply, he, map_zero, sub_zero]
    · intro i hi
      change VanishesOn _ (remove (cover s (p a)) (Cx.fiber.fst y)) ∧
        VanishesOn _ (remove (cover s (q a)) (Cx.fiber.snd y))
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨remove_self _ _, remove_self _ _⟩
      · exact ⟨remove_other _ (hv i hi).1, remove_other _ (hv i hi).2⟩

theorem relative_joint [Finite I] (hc : ∀ x, ∃ i, x ∈ Set.range ((p i).an s))
    (x : relCohom ℚ (u.an s) j) (hx : ∀ i, pullPairH s (sq i).w j x = 0) : x = 0 := by
  let := Fintype.ofFinite I
  have hd (d : D.pt s) : ∃ i, d ∈ Set.range ((q i).an s) := by
    obtain ⟨i,e,he⟩ := hc (u.an s d)
    obtain ⟨a, ⟨_,ha⟩, _⟩ := cart s (sq i) d e he
    exact ⟨i,a,ha⟩
  obtain ⟨y, _, rfl, hv⟩ := relative_vanishing s sq x hx Finset.univ
  suffices y = 0 by rw [this, Cx.cl_zero]
  apply Cx.fiber.ext
  · rw [map_zero]
    exact eq_zero_of_vanishes (fun i => (p i).an s) hc (fun i => (hv i (Finset.mem_univ i)).1)
  · rw [map_zero]
    exact eq_zero_of_vanishes (fun i => (q i).an s) hd (fun i => (hv i (Finset.mem_univ i)).2)

end StackMHS.Betti.FiniteTransfer
