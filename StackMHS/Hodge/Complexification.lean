module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Star.Module

/-!
# Complexification of rational spaces

We use the tensor product and base change maps directly. The conjugation of a
complexification is canonical, even when the rational space has no star operation.
-/

@[expose] public noncomputable section

open scoped TensorProduct ComplexConjugate
namespace StackMHS

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']

/-- Extension of scalars commutes with the image of a rational subspace. -/
theorem baseChange_map (P : Submodule ℚ V) (f : V →ₗ[ℚ] V') :
    (P.map f).baseChange ℂ = (P.baseChange ℂ).map (f.baseChange ℂ) := by
  apply le_antisymm
  · rw [Submodule.baseChange_le_iff_le_comap]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(1 : ℂ) ⊗ₜ[ℚ] v, Submodule.tmul_mem_baseChange_of_mem _ hv, rfl⟩
  · rw [Submodule.map_le_iff_le_comap, Submodule.baseChange_le_iff_le_comap]
    intro v hv
    exact Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) (show f v ∈ P.map f from ⟨v, hv, rfl⟩)

/-- Rational linear map conjugating the first tensor factor. -/
def conjRat (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ℂ ⊗[ℚ] V →ₗ[ℚ] ℂ ⊗[ℚ] V :=
  (starRingEnd ℂ).toAddMonoidHom.toRatLinearMap.rTensor V

@[simp]
lemma conjRat_tmul (z : ℂ) (v : V) : conjRat V (z ⊗ₜ[ℚ] v) = conj z ⊗ₜ[ℚ] v := rfl

theorem conjRat_involutive (V : Type*) [AddCommGroup V] [Module ℚ V] :
    Function.Involutive (conjRat V) := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Conjugation on the complexification as a semilinear involution. -/
def conjC (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ℂ ⊗[ℚ] V ≃ₛₗ[starRingEnd ℂ] ℂ ⊗[ℚ] V where
  toFun := conjRat V
  invFun := conjRat V
  map_add' := map_add _
  map_smul' z x := by
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp [TensorProduct.smul_tmul', smul_eq_mul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  left_inv := conjRat_involutive V
  right_inv := conjRat_involutive V

@[simp]
lemma conjC_tmul (z : ℂ) (v : V) : conjC V (z ⊗ₜ[ℚ] v) = conj z ⊗ₜ[ℚ] v := rfl

@[simp]
lemma conjC_conjC (x : ℂ ⊗[ℚ] V) : conjC V (conjC V x) = x :=
  (conjC V).left_inv x

/-- Complexification of a rational map commutes with conjugation. -/
theorem conjC_natural (f : V →ₗ[ℚ] V') (x : ℂ ⊗[ℚ] V) :
    conjC V' (f.baseChange ℂ x) = f.baseChange ℂ (conjC V x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a v => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Conjugation of subspaces. The inverse image form makes membership transparent. -/
def conjSub : Submodule ℂ (ℂ ⊗[ℚ] V) ≃o Submodule ℂ (ℂ ⊗[ℚ] V) :=
  (Submodule.orderIsoMapComap (conjC V)).symm

@[simp]
lemma mem_conjSub {S : Submodule ℂ (ℂ ⊗[ℚ] V)} {x : ℂ ⊗[ℚ] V} :
    x ∈ conjSub S ↔ conjC V x ∈ S := Iff.rfl

@[simp]
lemma conjSub_conjSub (S : Submodule ℂ (ℂ ⊗[ℚ] V)) : conjSub (conjSub S) = S := by
  ext
  simp

/-- Any subspace defined over ℚ is invariant under conjugation. -/
@[simp]
lemma conjSub_baseChange (P : Submodule ℚ V) :
    conjSub (P.baseChange ℂ) = P.baseChange ℂ := by
  have h : P.baseChange ℂ ≤ conjSub (P.baseChange ℂ) := by
    rw [Submodule.baseChange_le_iff_le_comap]
    intro v hv
    change (1 : ℂ) ⊗ₜ[ℚ] v ∈ conjSub (P.baseChange ℂ)
    rw [mem_conjSub, conjC_tmul, map_one]
    exact Submodule.tmul_mem_baseChange_of_mem _ hv
  exact le_antisymm (((conjSub (V := V)).monotone h).trans_eq (conjSub_conjSub _)) h

end StackMHS
