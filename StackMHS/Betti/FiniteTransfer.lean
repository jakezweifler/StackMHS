module

public import StackMHS.Betti.FiniteTransferLifts
public import Mathlib.Algebra.Module.LinearMap.Rat
public import StackMHS.Betti.Singular.PullH

/-!
# Normalized transfer for rational singular cohomology

The transfer averages a cochain over lifts of each singular simplex.
The average is zero on an empty fiber. It commutes with the singular
differential and with cartesian change of base. For surjective covers
the transfer is already a left inverse to pullback on cochains.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteCover

section Mean

variable {I J : Type} [Finite I] [Finite J]

def mean (I : Type) [Finite I] : (I → ℚ) →+ ℚ := by
  let := Fintype.ofFinite I
  exact
    { toFun := fun f => (∑ i, f i) / Fintype.card I
      map_zero' := by simp
      map_add' := by intros; simp [Finset.sum_add_distrib, add_div] }

theorem mean_equiv (e : I ≃ J) (f : J → ℚ) :
    mean I (f ∘ e) = mean J f := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  change (∑ i, f (e i)) / Fintype.card I = (∑ j, f j) / Fintype.card J
  rw [Fintype.card_congr e, Equiv.sum_comp e]

theorem mean_const (I : Type) [Finite I] [Nonempty I] (x : ℚ) :
    mean I (fun _ => x) = x := by
  let := Fintype.ofFinite I
  change (∑ _i : I, x) / Fintype.card I = x
  have hn : (Fintype.card I : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [nsmul_eq_mul, mul_comm, hn]

end Mean

variable {E X A B : Type} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace B] {p : C(E,X)} (hp : FiniteCover p)
    {i j : ℤ} {m n : ℕ}

/-- Average over lifts of σ. -/
def average (hp : FiniteCover p) (σ : C(simplex n,X)) : (C(simplex n,E) → ℚ) →+ ℚ :=
  have := hp.finite_lifts σ
  (mean (Lift p σ)).comp
    { toFun := fun c u => c u.val
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

theorem average_precomp (σ : C(simplex n,X)) (f : C(simplex m,simplex n))
    (c : C(simplex m,E) → ℚ) :
    average hp σ (fun u => c (u.comp f)) = average hp (σ.comp f) c := by
  have := hp.finite_lifts σ
  have := hp.finite_lifts (σ.comp f)
  have h := mean_equiv (precompEquiv hp σ f) (fun v => c v.val)
  simp only [Function.comp_def, precompEquiv_apply] at h
  exact h

theorem average_pull (hs : Function.Surjective p) (σ : C(simplex n,X))
    (c : C(simplex n,X) → ℚ) :
    average hp σ (fun u => c (p.comp u)) = c σ := by
  have := hp.finite_lifts σ
  have := hp.nonempty_lifts σ hs
  change mean (Lift p σ) (fun u => c (p.comp u.val)) = _
  exact (congrArg (mean (Lift p σ)) (funext fun u => congrArg c u.property)).trans
    (mean_const (Lift p σ) (c σ))

/-- Degreewise transfer, including negative degrees of the cochain model. -/
def transferAt (hp : FiniteCover p) (i : ℤ) : (cochain ℚ E).E i →+ (cochain ℚ X).E i :=
  match i with
  | .ofNat n =>
    { toFun := fun x => (eval n rfl).symm (fun σ => average hp σ (eval n rfl x))
      map_zero' := by simp; rfl
      map_add' := by intros; simp only [map_add]; apply congrArg; funext σ; rfl }
  | .negSucc _ => 0

theorem eval_transferAt (h : (n : ℤ) = i) (x : (cochain ℚ E).E i) (σ : C(simplex n,X)) :
    eval n h (transferAt hp i x) σ = average hp σ (eval n h x) := by
  subst i
  rfl

private theorem eval_diff (h : i + 1 = j) (hn : ((n + 1 : ℕ) : ℤ) = j)
    (x : (cochain ℚ E).E i) :
    eval (n + 1) hn ((cochain ℚ E).d h x) =
      altSum (fun k : Fin (n + 2) => fun u : C(simplex (n + 1),E) =>
        eval n (by omega) x (u.comp (face k))) := by
  funext u
  rw [eval_d hn h]
  simp only [altSum, Finset.sum_apply, Pi.smul_apply]

/-- Transferring a rational singular cochain commutes with the differential. -/
def transfer (hp : FiniteCover p) : cochain ℚ E ⟶ₖ cochain ℚ X where
  f := transferAt hp
  comm {i j} h x := by
    cases i with
    | negSucc i => rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero]
    | ofNat n =>
      have hn : ((n + 1 : ℕ) : ℤ) = j := h
      refine eval_ext (n + 1) hn fun σ => ?_
      rw [eval_d hn h, eval_transferAt, eval_diff h hn, map_altSum]
      refine congrArg altSum (funext fun k => ?_)
      rw [eval_transferAt]
      exact (average_precomp hp σ (face k) _).symm

@[simp] theorem eval_transfer (h : (n : ℤ) = i) (x : (cochain ℚ E).E i) (σ : C(simplex n,X)) :
    eval n h ((transfer hp).f i x) σ = average hp σ (eval n h x) :=
  eval_transferAt hp h x σ

theorem transfer_pull (hs : Function.Surjective p) :
    (transfer hp).comp (pull ℚ p) = Cx.Hom.id _ := by
  refine Cx.Hom.ext fun i x => ?_
  cases i with
  | negSucc n => exact Subsingleton.elim _ _
  | ofNat n =>
    apply eval_ext n rfl
    intro σ
    exact average_pull hp hs σ (eval n rfl x)

/-- Rational transfer on cohomology. -/
def transferH (hp : FiniteCover p) (i : ℤ) : cohom ℚ E i →ₗ[ℚ] cohom ℚ X i :=
  ((transfer hp).H i).toRatLinearMap

@[simp] theorem transferH_pullH (hs : Function.Surjective p) (x : cohom ℚ X i) :
    transferH hp i (pullH ℚ p i x) = x := by
  change ((transfer hp).H i).comp ((pull ℚ p).H i) x = x
  rw [← Cx.Hom.comp_H, transfer_pull hp hs, Cx.Hom.id_H]
  rfl

include hp in
theorem pullH_injective (hs : Function.Surjective p) (i : ℤ) :
    Function.Injective (pullH ℚ p i) :=
  Function.LeftInverse.injective (transferH_pullH hp hs)

section BaseChange

variable {q : C(A,B)} (f : C(A,E)) (g : C(B,X))
    (comm : p.comp f = g.comp q)
    (cart : ∀ (b : B) (e : E), p e = g b → ∃! a : A, f a = e ∧ q a = b)
    (hq : FiniteCover q)

include comm cart

theorem average_baseChange (σ : C(simplex n,B)) (c : C(simplex n,E) → ℚ) :
    average hq σ (fun v => c (f.comp v)) = average hp (g.comp σ) c := by
  have := hp.finite_lifts (g.comp σ)
  have := hq.finite_lifts σ
  have h := mean_equiv (baseChangeEquiv f g comm cart hp hq σ) (fun v => c v.val)
  simp only [Function.comp_def, baseChangeEquiv_apply] at h
  exact h

theorem transfer_baseChange :
    (transfer hq).comp (pull ℚ f) = (pull ℚ g).comp (transfer hp) := by
  refine Cx.Hom.ext fun i x => ?_
  cases i with
  | negSucc n => exact Subsingleton.elim _ _
  | ofNat n =>
    apply eval_ext n rfl
    intro σ
    exact average_baseChange hp f g comm cart hq σ (eval n rfl x)

theorem transferH_baseChange (x : cohom ℚ E i) :
    transferH hq i (pullH ℚ f i x) = pullH ℚ g i (transferH hp i x) := by
  change ((transfer hq).H i).comp ((pull ℚ f).H i) x =
    ((pull ℚ g).H i).comp ((transfer hp).H i) x
  rw [← Cx.Hom.comp_H, ← Cx.Hom.comp_H, transfer_baseChange hp f g comm cart hq]

end BaseChange
end StackMHS.Betti.FiniteCover
