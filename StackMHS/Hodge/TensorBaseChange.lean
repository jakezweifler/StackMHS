module

public import StackMHS.Hodge.Complexification
public import StackMHS.Hodge.Deligne.Tensor

/-!
# Tensor product and complexification

The complex tensor product of two complexifications is canonically the
complexification of the rational tensor product. We transport the bilinear map
along mathlib's comparison, and prove its compatibility with rational maps,
conjugation, and convolution of subspaces. No finite-dimensionality is needed.

This is the coordinate-free substitute for the coordinate calculations of
OpenAI, `lean/OAI/NumberTheory/Transcendence/Groups/Hodge/Tens.lean`,
revision `25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache 2.0).
-/

@[expose] public noncomputable section

open scoped TensorProduct ComplexConjugate
open OAI.NumberTheory.Transcendence.Groups

namespace StackMHS

variable {U V U' V' : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup U'] [Module ℚ U'] [AddCommGroup V'] [Module ℚ V']

/-- The canonical complex bilinear pairing into the complexified rational tensor product. -/
def tmulC (U V : Type*) [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V] :
    (ℂ ⊗[ℚ] U) →ₗ[ℂ] (ℂ ⊗[ℚ] V) →ₗ[ℂ] ℂ ⊗[ℚ] (U ⊗[ℚ] V) :=
  (TensorProduct.mk ℂ _ _).compr₂
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ U V).symm.toLinearMap

theorem isTensorProduct_tmulC (U V : Type*) [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] : IsTensorProduct (tmulC U V) :=
  (TensorProduct.isTensorProduct ℂ _ _).compr₂_linearEquiv
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℚ ℂ U V).symm

@[simp] theorem tmulC_tmul (a b : ℂ) (u : U) (v : V) :
    tmulC U V (a ⊗ₜ[ℚ] u) (b ⊗ₜ[ℚ] v) = (a * b) ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul ℚ ℂ u v a b

theorem conjC_tmulC (x : ℂ ⊗[ℚ] U) (y : ℂ ⊗[ℚ] V) :
    conjC _ (tmulC U V x y) = tmulC U V (conjC U x) (conjC V y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b v => simp

theorem baseChange_map_tmulC (f : U →ₗ[ℚ] U') (g : V →ₗ[ℚ] V')
    (x : ℂ ⊗[ℚ] U) (y : ℂ ⊗[ℚ] V) :
    (TensorProduct.map f g).baseChange ℂ (tmulC U V x y) =
      tmulC U' V' (f.baseChange ℂ x) (g.baseChange ℂ y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b v => simp

/-- Complexifying the subspace spanned by tensors is the same as forming
the span from the complexified factors. -/
theorem baseChange_map₂_tmul (S : Submodule ℚ U) (T : Submodule ℚ V) :
    (Submodule.map₂ (TensorProduct.mk ℚ U V) S T).baseChange ℂ =
      Submodule.map₂ (tmulC U V) (S.baseChange ℂ) (T.baseChange ℂ) := by
  apply le_antisymm
  · rw [Submodule.baseChange_le_iff_le_comap, Submodule.map₂_le]
    intro u hu v hv
    change (1 : ℂ) ⊗ₜ[ℚ] (u ⊗ₜ[ℚ] v) ∈
      Submodule.map₂ (tmulC U V) (S.baseChange ℂ) (T.baseChange ℂ)
    simpa only [tmulC_tmul, one_mul] using Submodule.apply_mem_map₂ (tmulC U V)
      (Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) hu)
      (Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) hv)
  · rw [Submodule.baseChange_eq_span ℂ S, Submodule.baseChange_eq_span ℂ T,
      Submodule.map₂_span_span, Submodule.span_le]
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    simp only [TensorProduct.mk_apply, tmulC_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem _ (Submodule.apply_mem_map₂ _ hu hv)

theorem conjSub_eq_map (S : Submodule ℂ (ℂ ⊗[ℚ] U)) :
    conjSub S = S.map (conjC U).toLinearMap := by
  ext x
  rw [mem_conjSub, Submodule.mem_map]
  constructor
  · exact fun h => ⟨conjC U x, h, conjC_conjC x⟩
  · rintro ⟨y, hy, rfl⟩
    exact (conjC_conjC y).symm ▸ hy

variable {ι : Type*} [Add ι]

theorem baseChange_convSub (A : ι → Submodule ℚ U) (B : ι → Submodule ℚ V) (k : ι) :
    (convSub (TensorProduct.mk ℚ U V) A B k).baseChange ℂ =
      convSub (tmulC U V) (fun i => (A i).baseChange ℂ) (fun j => (B j).baseChange ℂ) k := by
  simp only [convSub, Submodule.baseChange_iSup, baseChange_map₂_tmul]

theorem conjSub_convSub (A : ι → Submodule ℂ (ℂ ⊗[ℚ] U))
    (B : ι → Submodule ℂ (ℂ ⊗[ℚ] V)) (k : ι) :
    conjSub (convSub (tmulC U V) A B k) =
      convSub (tmulC U V) (fun i => conjSub (A i)) (fun j => conjSub (B j)) k := by
  simp only [conjSub_eq_map]
  exact map_convSub (f := tmulC U V) (f' := tmulC U V) (a := (conjC U).toLinearMap)
    (b := (conjC V).toLinearMap) (c := (conjC _).toLinearMap) conjC_tmulC A B k

/-- Symmetry commutes with the scalar comparison. -/
theorem baseChange_comm_tmulC (x : ℂ ⊗[ℚ] U) (y : ℂ ⊗[ℚ] V) :
    (TensorProduct.comm ℚ U V).toLinearMap.baseChange ℂ (tmulC U V x y) =
      tmulC V U y x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul b v => simp [mul_comm a b]

/-- Associativity commutes with the scalar comparison. -/
theorem baseChange_assoc_tmulC {Z : Type*} [AddCommGroup Z] [Module ℚ Z]
    (x : ℂ ⊗[ℚ] U) (y : ℂ ⊗[ℚ] V) (z : ℂ ⊗[ℚ] Z) :
    (TensorProduct.assoc ℚ U V Z).toLinearMap.baseChange ℂ
      (tmulC _ Z (tmulC U V x y) z) = tmulC U _ x (tmulC V Z y z) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul b v =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul c w => simp [mul_assoc]

/-- The right unit after extending scalars is complex scalar multiplication. -/
theorem baseChange_rid_tmulC (x : ℂ ⊗[ℚ] U) (y : ℂ ⊗[ℚ] ℚ) :
    (TensorProduct.rid ℚ U).toLinearMap.baseChange ℂ (tmulC U ℚ x y) =
      (TensorProduct.rid ℚ ℂ y) • x := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, smul_add, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, add_smul, hy, hy']
    | tmul b q =>
      simp only [tmulC_tmul, LinearMap.baseChange_tmul, LinearEquiv.coe_coe,
        TensorProduct.rid_tmul, TensorProduct.smul_tmul', smul_eq_mul,
        TensorProduct.tmul_smul, smul_mul_assoc, mul_comm b a]

end StackMHS
