module

public import StackMHS.Betti.FiniteTransfer
public import StackMHS.Hodge.Cx.HomScalar

/-!
# Transfer after a splitting base change

Suppose a finite family of maps over a base change lists the points
of each fiber exactly once. Pullback of the transfer then equals the
average of the pullbacks by those maps. Empty families are allowed.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteCover

variable {E X B I : Type} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace B]
    {p : C(E,X)} (hp : FiniteCover p) (g : C(B,X)) (u : I → C(B,E))
    (over : ∀ i, p.comp (u i) = g)
    (enumerates : ∀ (b : B) (e : E), p e = g b → ∃! i : I, u i b = e)

include over enumerates

/-- A splitting family enumerates the lifts of every singular simplex of B. -/
def sheetEquiv {n : ℕ} (σ : C(simplex n,B)) : I ≃ Lift p (g.comp σ) := by
  let v : I → Lift p (g.comp σ) :=
    fun i => ⟨(u i).comp σ, by rw [← ContinuousMap.comp_assoc, over]⟩
  refine Equiv.ofBijective v ⟨?_, ?_⟩
  · intro i j h
    let b := σ (vertex 0)
    have e : p (u i b) = g b := DFunLike.congr_fun (over i) b
    exact (enumerates b (u i b) e).unique rfl
      (DFunLike.congr_fun (congrArg Subtype.val h.symm) (vertex 0))
  · intro τ
    let a := vertex (0 : Fin (n+1))
    obtain ⟨i, hi, _⟩ := enumerates (σ a) (τ.val a) (DFunLike.congr_fun τ.property a)
    exact ⟨i, (hp.evalEquiv _ a).injective (Subtype.ext hi)⟩

variable [Fintype I]

theorem average_split {n : ℕ} (σ : C(simplex n,B)) (c : C(simplex n,E) → ℚ) :
    hp.average (g.comp σ) c = (Fintype.card I : ℚ)⁻¹ • ∑ i, c ((u i).comp σ) := by
  have := hp.finite_lifts (g.comp σ)
  let := Fintype.ofFinite (Lift p (g.comp σ))
  let e := sheetEquiv hp g u over enumerates σ
  change (∑ τ : Lift p (g.comp σ), c τ.val) / Fintype.card (Lift p (g.comp σ)) = _
  rw [← Fintype.card_congr e, ← Equiv.sum_comp e (fun τ => c τ.val)]
  rw [div_eq_inv_mul]
  rfl

theorem transfer_split :
    (pull ℚ g).comp hp.transfer = (Fintype.card I : ℚ)⁻¹ • ∑ i, pull ℚ (u i) := by
  refine Cx.Hom.ext fun j x => ?_
  cases j with
  | negSucc n => exact Subsingleton.elim _ _
  | ofNat n =>
    apply eval_ext n rfl
    intro σ
    change average hp (g.comp σ) (eval n rfl x) = _
    rw [average_split hp g u over enumerates, Cx.Hom.smul_f, Cx.Hom.sum_f,
      AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply, map_rat_smul, map_sum,
      Pi.smul_apply, Finset.sum_apply]
    rfl

theorem transferH_split {j : ℤ} (x : cohom ℚ E j) :
    pullH ℚ g j (hp.transferH j x) =
      (Fintype.card I : ℚ)⁻¹ • ∑ i, pullH ℚ (u i) j x := by
  change ((pull ℚ g).H j).comp (hp.transfer.H j) x = _
  rw [← Cx.Hom.comp_H, transfer_split hp g u over enumerates, Cx.Hom.smul_H,
    Cx.Hom.sum_H, AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply]
  rfl

end StackMHS.Betti.FiniteCover
