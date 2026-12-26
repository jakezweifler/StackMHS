module

public import StackMHS.Hodge.Subquotient
public import Mathlib.LinearAlgebra.Dual.BaseChange

/-!
# The complexification of a rational dual

Transport annihilators through mathlib's canonical scalar extension equivalence
for duals. This avoids choosing coordinates or a complex bilinear form on the
original space. The pairing below is bilinear, so conjugation acts on both inputs.
-/

@[expose] public noncomputable section

open scoped TensorProduct ComplexConjugate
open Module

namespace StackMHS

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- Duality commutes with extension of scalars on finite-dimensional spaces. -/
def dualBaseChange (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] :
    ℂ ⊗[ℚ] Dual ℚ V ≃ₗ[ℂ] Dual ℂ (ℂ ⊗[ℚ] V) :=
  (TensorProduct.isBaseChange ℚ V ℂ).toDualBaseChange

@[simp] theorem dualBaseChange_tmul (z w : ℂ) (φ : Dual ℚ V) (x : V) :
    dualBaseChange V (z ⊗ₜ[ℚ] φ) (w ⊗ₜ[ℚ] x) = w * (z * (φ x : ℂ)) := by
  rw [show w ⊗ₜ[ℚ] x = w • ((1 : ℂ) ⊗ₜ[ℚ] x) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  exact congrArg (w * ·) ((TensorProduct.isBaseChange ℚ V ℂ).toDualBaseChange_tmul z φ x)

/-- Evaluating a complexified transpose is the same as precomposition. -/
theorem dualBaseChange_natural (f : U →ₗ[ℚ] V) (φ : ℂ ⊗[ℚ] Dual ℚ V) (x : ℂ ⊗[ℚ] U) :
    dualBaseChange U (f.dualMap.baseChange ℂ φ) x =
      dualBaseChange V φ (f.baseChange ℂ x) := by
  induction φ using TensorProduct.inductionOn with
  | add φ ψ hφ hψ => simp only [map_add, LinearMap.add_apply, hφ, hψ]
  | tmul z ψ =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w y => simp

/-- Evaluation on the rational double dual complexifies to evaluation on the
complex double dual, via the canonical identifications. -/
theorem dualBaseChange_eval (x : ℂ ⊗[ℚ] V) (φ : ℂ ⊗[ℚ] Dual ℚ V) :
    dualBaseChange (Dual ℚ V) ((Dual.eval ℚ V).baseChange ℂ x) φ = dualBaseChange V φ x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul w y =>
    induction φ using TensorProduct.inductionOn with
    | add φ ψ hφ hψ => simp only [map_add, LinearMap.add_apply, hφ, hψ]
    | tmul z ψ => simp [mul_left_comm]

/-- The evaluation pairing is defined over ℚ. -/
theorem dualBaseChange_conj (φ : ℂ ⊗[ℚ] Dual ℚ V) (x : ℂ ⊗[ℚ] V) :
    dualBaseChange V (conjC (Dual ℚ V) φ) (conjC V x) = conj (dualBaseChange V φ x) := by
  induction φ using TensorProduct.inductionOn with
  | add φ ψ hφ hψ => simp only [map_add, LinearMap.add_apply, hφ, hψ]
  | tmul z ψ =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul w y => simp

/-- Annihilator of a complex subspace, realized on the complexified rational dual. -/
def annihilatorℂ (S : Submodule ℂ (ℂ ⊗[ℚ] V)) : Submodule ℂ (ℂ ⊗[ℚ] Dual ℚ V) :=
  S.dualAnnihilator.comap (dualBaseChange V).toLinearMap

theorem mem_annihilatorℂ {S : Submodule ℂ (ℂ ⊗[ℚ] V)} {φ : ℂ ⊗[ℚ] Dual ℚ V} :
    φ ∈ annihilatorℂ S ↔ ∀ x ∈ S, dualBaseChange V φ x = 0 :=
  Submodule.mem_dualAnnihilator _

/-- The annihilator of a rational subspace commutes with complexification.
Apply flatness to the kernel of the dual restriction map. -/
theorem baseChange_dualAnnihilator (P : Submodule ℚ V) :
    P.dualAnnihilator.baseChange ℂ = annihilatorℂ (P.baseChange ℂ) := by
  change (LinearMap.ker P.subtype.dualMap).baseChange ℂ =
    (LinearMap.range (P.subtype.baseChange ℂ)).dualAnnihilator.comap (dualBaseChange V).toLinearMap
  rw [baseChange_ker, ← LinearMap.ker_dualMap_eq_dualAnnihilator_range]
  ext φ
  rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker,
    ← (dualBaseChange P).injective.eq_iff, map_zero]
  simp only [LinearMap.ext_iff, dualBaseChange_natural, LinearMap.dualMap_apply,
    LinearEquiv.coe_coe, LinearMap.zero_apply]

/-- The conjugate of an annihilator is the annihilator of the conjugate. -/
theorem conjSub_annihilatorℂ (S : Submodule ℂ (ℂ ⊗[ℚ] V)) :
    conjSub (annihilatorℂ S) = annihilatorℂ (conjSub S) := by
  ext φ
  rw [mem_conjSub, mem_annihilatorℂ, mem_annihilatorℂ]
  constructor
  · intro h x hx
    have e := h (conjC V x) (mem_conjSub.mp hx)
    rwa [dualBaseChange_conj, map_eq_zero_iff _ (starRingEnd ℂ).injective] at e
  · intro h x hx
    have e := h (conjC V x) (by simpa)
    simpa only [conjC_conjC, e, map_zero] using dualBaseChange_conj φ (conjC V x)

@[simp] theorem annihilatorℂ_bot :
    annihilatorℂ (⊥ : Submodule ℂ (ℂ ⊗[ℚ] V)) = ⊤ := by
  rw [annihilatorℂ, Submodule.dualAnnihilator_bot, Submodule.comap_top]

@[simp] theorem annihilatorℂ_top :
    annihilatorℂ (⊤ : Submodule ℂ (ℂ ⊗[ℚ] V)) = ⊥ := by
  rw [annihilatorℂ, Submodule.dualAnnihilator_top, Submodule.comap_bot,
    LinearMap.ker_eq_bot.mpr (dualBaseChange V).injective]

end StackMHS
