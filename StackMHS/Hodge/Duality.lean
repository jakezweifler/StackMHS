module

public import StackMHS.Hodge.Dual
public import StackMHS.Hodge.Tensor
public import Mathlib.LinearAlgebra.Contraction

/-!
# Evaluation and coevaluation of mixed Hodge structures

Evaluation respects the tensor filtrations by vanishing on complementary steps.
Apply this principle separately to each factor to identify the dual of a tensor
product with the tensor product of the duals. The transpose of evaluation then
gives coevaluation without choosing a basis. Compare Deligne, *Théorie de Hodge II*,
§2.3, and the complex evaluation pairing in `IsOpposed.tripleBilinear_eval`.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module OAI.NumberTheory.Transcendence.Groups

namespace StackMHS

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]

omit [FiniteDimensional ℚ U] in
/-- Complexify a bilinear form with values in the rational unit line. -/
theorem dualBaseChange_curry (f : U ⊗[ℚ] V →ₗ[ℚ] ℚ) (x : ℂ ⊗[ℚ] U) (y : ℂ ⊗[ℚ] V) :
    dualBaseChange V ((TensorProduct.curry f).baseChange ℂ x) y =
      TensorProduct.rid ℚ ℂ (f.baseChange ℂ (tmulC U V x y)) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b v => simp [Rat.smul_def, mul_assoc, mul_left_comm, mul_comm]

/-- Complexifying the tensor product of functionals multiplies their evaluations. -/
theorem dualBaseChange_dualDistrib (φ : ℂ ⊗[ℚ] Dual ℚ U) (ψ : ℂ ⊗[ℚ] Dual ℚ V)
    (x : ℂ ⊗[ℚ] U) (y : ℂ ⊗[ℚ] V) :
    dualBaseChange (U ⊗[ℚ] V) ((TensorProduct.dualDistrib ℚ U V).baseChange ℂ
      (tmulC (Dual ℚ U) (Dual ℚ V) φ ψ)) (tmulC U V x y) =
      dualBaseChange U φ x * dualBaseChange V ψ y := by
  induction φ using TensorProduct.inductionOn with
  | add φ φ' hφ hφ' => simp only [map_add, LinearMap.add_apply, hφ, hφ', add_mul]
  | tmul a u =>
    induction ψ using TensorProduct.inductionOn with
    | add ψ ψ' hψ hψ' => simp only [map_add, LinearMap.add_apply, hψ, hψ', mul_add]
    | tmul b v =>
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx', add_mul]
      | tmul c r =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' => simp only [map_add, hy, hy', mul_add]
        | tmul d s => simp [mul_assoc, mul_left_comm]

namespace MHS

variable {M : MHS U} {N : MHS V}

/-- The canonical evaluation pairing on a mixed Hodge structure. -/
def evaluation (M : MHS U) : Hom (M.dual.tensor M) (tate 0) :=
  Hom.ofTensor (contractLeft ℚ U) (by
    intro i j φ x hφ hx
    rw [tate_W]
    split
    · exact Submodule.mem_top
    · exact (Submodule.mem_bot _).mpr ((Submodule.mem_dualAnnihilator _).mp hφ x
        (M.monoW (by omega) hx))) (by
    intro i j φ x hφ hx
    rw [tate_F]
    split
    · exact Submodule.mem_top
    · rw [Submodule.mem_bot, ← (TensorProduct.rid ℚ ℂ).injective.eq_iff,
        map_zero, ← dualBaseChange_curry,
        show TensorProduct.curry (contractLeft ℚ U) = LinearMap.id by rfl,
        LinearMap.baseChange_id, LinearMap.id_apply]
      exact mem_annihilatorℂ.mp hφ x (M.antiF (by omega) hx))

@[simp] theorem evaluation_toLinearMap (M : MHS U) :
    M.evaluation.toLinearMap = contractLeft ℚ U := rfl

@[simp] theorem evaluation_tmul (M : MHS U) (φ : Dual ℚ U) (x : U) :
    M.evaluation (φ ⊗ₜ[ℚ] x) = φ x := rfl

/-- Transposing a filtered bilinear pairing gives a morphism to the dual. -/
def Hom.curryDual (f : Hom (M.tensor N) (tate 0)) : Hom M N.dual where
  toLinearMap := TensorProduct.curry f.toLinearMap
  mapW i := by
    rintro _ ⟨u, hu, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr fun v hv => ?_
    have h := f.mapW _ ⟨_, tmul_mem_W hu hv, rfl⟩
    rw [tate_W, ite_eq_right (by omega), Submodule.mem_bot] at h
    exact h
  mapF i := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_annihilatorℂ.mpr fun y hy => ?_
    have h := f.mapF _ ⟨_, tmulC_mem_F hx hy, rfl⟩
    rw [tate_F, ite_eq_right (by omega), Submodule.mem_bot] at h
    rw [dualBaseChange_curry, h, map_zero]

@[simp] theorem Hom.curryDual_apply (f : Hom (M.tensor N) (tate 0)) (x : U) (y : V) :
    f.curryDual x y = f (x ⊗ₜ[ℚ] y) := rfl

/-- Morphisms to the dual classify rational pairings into ℚ(0). -/
def pairingEquiv (M : MHS U) (N : MHS V) : Hom (M.tensor N) (tate 0) ≃ Hom M N.dual where
  toFun := Hom.curryDual
  invFun f := N.evaluation.comp (f.tensor (Hom.id N))
  left_inv _ := Hom.ext (TensorProduct.ext' fun _ _ => rfl)
  right_inv _ := Hom.ext rfl

/-- Naturality of the evaluation pairing. -/
theorem evaluation_natural (f : Hom M N) :
    M.evaluation.comp (f.dual.tensor (Hom.id M)) =
      N.evaluation.comp ((Hom.id N.dual).tensor f) :=
  Hom.ext (TensorProduct.ext' fun _ _ => rfl)

/-- The canonical map from a tensor of duals to the dual of a tensor.
At each pair of complementary levels, one of the two evaluations vanishes. -/
def dualDistrib (M : MHS U) (N : MHS V) :
    Hom (M.dual.tensor N.dual) (M.tensor N).dual :=
  Hom.ofTensor (TensorProduct.dualDistrib ℚ U V) (by
    intro i j φ ψ hφ hψ
    apply (Submodule.mem_dualAnnihilator _).mpr
    let l := TensorProduct.dualDistrib ℚ U V (φ ⊗ₜ[ℚ] ψ)
    suffices h : (M.tensor N).W (-1 - (i + j)) ≤ LinearMap.ker l from fun _ hx => h hx
    refine convSub_le fun r s hrs => Submodule.map₂_le.mpr ?_
    intro x hx y hy
    rw [LinearMap.mem_ker, TensorProduct.mk_apply, TensorProduct.dualDistrib_apply, mul_eq_zero]
    by_cases hr : r ≤ -1 - i
    · exact Or.inl ((Submodule.mem_dualAnnihilator _).mp hφ x (M.monoW hr hx))
    · exact Or.inr ((Submodule.mem_dualAnnihilator _).mp hψ y (N.monoW (by omega) hy))) (by
    intro i j φ ψ hφ hψ
    apply mem_annihilatorℂ.mpr
    let l := dualBaseChange (U ⊗[ℚ] V) ((TensorProduct.dualDistrib ℚ U V).baseChange ℂ
      (tmulC (Dual ℚ U) (Dual ℚ V) φ ψ))
    suffices h : (M.tensor N).F (1 - (i + j)) ≤ LinearMap.ker l from fun _ hx => h hx
    refine convSub_le fun r s hrs => Submodule.map₂_le.mpr ?_
    intro x hx y hy
    rw [LinearMap.mem_ker, dualBaseChange_dualDistrib, mul_eq_zero]
    by_cases hr : 1 - i ≤ r
    · exact Or.inl (mem_annihilatorℂ.mp hφ x (M.antiF hr hx))
    · exact Or.inr (mem_annihilatorℂ.mp hψ y (N.antiF (by omega) hy)))

@[simp] theorem dualDistrib_toLinearMap (M : MHS U) (N : MHS V) :
    (M.dualDistrib N).toLinearMap = TensorProduct.dualDistrib ℚ U V := rfl

@[simp] theorem dualDistrib_apply (M : MHS U) (N : MHS V)
    (φ : Dual ℚ U) (ψ : Dual ℚ V) (x : U) (y : V) :
    M.dualDistrib N (φ ⊗ₜ[ℚ] ψ) (x ⊗ₜ[ℚ] y) = φ x * ψ y := rfl

theorem dualDistrib_bijective (M : MHS U) (N : MHS V) :
    Function.Bijective (M.dualDistrib N).toLinearMap := by
  rw [dualDistrib_toLinearMap, ← TensorProduct.toLinearMap_dualDistribEquiv]
  exact (TensorProduct.dualDistribEquiv ℚ U V).bijective

/-- Inverse morphism to the canonical map from the tensor product of the duals. -/
def dualDistribInv (M : MHS U) (N : MHS V) :
    Hom (M.tensor N).dual (M.dual.tensor N.dual) :=
  (M.dualDistrib N).inverse (M.dualDistrib_bijective N)

@[simp] theorem dualDistribInv_comp (M : MHS U) (N : MHS V) :
    (M.dualDistribInv N).comp (M.dualDistrib N) = Hom.id (M.dual.tensor N.dual) :=
  (M.dualDistrib N).inverse_comp _

@[simp] theorem dualDistrib_comp (M : MHS U) (N : MHS V) :
    (M.dualDistrib N).comp (M.dualDistribInv N) = Hom.id (M.tensor N).dual :=
  (M.dualDistrib N).comp_inverse _

/-- Evaluation identifies tensors in M ⊗ N∨ with
functionals on M∨ ⊗ N. This is the duality map used for coevaluation. -/
def tensorDual (M : MHS U) (N : MHS V) : Hom (M.tensor N.dual) (M.dual.tensor N).dual :=
  (M.dual.dualDistrib N).comp (M.toDoubleDual.tensor (Hom.id N.dual))

@[simp] theorem tensorDual_tmul (M : MHS U) (N : MHS V)
    (u : U) (ψ : Dual ℚ V) (φ : Dual ℚ U) (v : V) :
    M.tensorDual N (u ⊗ₜ[ℚ] ψ) (φ ⊗ₜ[ℚ] v) = φ u * ψ v := rfl

/-- Inverse to the tensor duality map. -/
def tensorDualInv (M : MHS U) (N : MHS V) : Hom (M.dual.tensor N).dual (M.tensor N.dual) :=
  (M.fromDoubleDual.tensor (Hom.id N.dual)).comp (M.dual.dualDistribInv N)

@[simp] theorem tensorDualInv_comp (M : MHS U) (N : MHS V) :
    (M.tensorDualInv N).comp (M.tensorDual N) = Hom.id (M.tensor N.dual) := by
  simp only [tensorDual, tensorDualInv, Hom.comp_assoc,
    ← Hom.comp_assoc (M.dual.dualDistribInv N), dualDistribInv_comp, Hom.id_comp,
    ← Hom.tensor_comp, fromDoubleDual_comp, Hom.tensor_id]

@[simp] theorem tensorDual_comp (M : MHS U) (N : MHS V) :
    (M.tensorDual N).comp (M.tensorDualInv N) = Hom.id (M.dual.tensor N).dual := by
  simp only [tensorDual, tensorDualInv, Hom.comp_assoc,
    ← Hom.comp_assoc (M.toDoubleDual.tensor _), ← Hom.tensor_comp, toDoubleDual_comp,
    Hom.id_comp, Hom.tensor_id, dualDistrib_comp]

/-- The canonical element of ℚ(0)∨, sending the rational generator to 1. -/
def unitToDual : Hom (tate 0) (tate 0).dual where
  toLinearMap := (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).symm.toLinearMap
  mapW i := by rw [dual_tate, neg_zero]; exact (tateMap 0 _).mapW i
  mapF p := by rw [dual_tate, neg_zero]; exact (tateMap 0 _).mapF p

@[simp] theorem unitToDual_apply (a b : ℚ) : unitToDual a b = b * a := rfl

/-- The coevaluation of a mixed Hodge structure, defined as the transpose of evaluation
using the tensor duality map. -/
def coevaluation (M : MHS U) : Hom (tate 0) (M.tensor M.dual) :=
  (M.tensorDualInv M).comp (M.evaluation.dual.comp unitToDual)

theorem coevaluation_spec (M : MHS U) :
    (M.tensorDual M).comp M.coevaluation = M.evaluation.dual.comp unitToDual := by
  rw [coevaluation, ← Hom.comp_assoc, tensorDual_comp, Hom.id_comp]

@[simp] theorem tensorDual_coevaluation (M : MHS U) (a : ℚ) (φ : Dual ℚ U) (u : U) :
    M.tensorDual M (M.coevaluation a) (φ ⊗ₜ[ℚ] u) = φ u * a :=
  congrArg (fun f : Hom (tate 0) (M.dual.tensor M).dual => f a (φ ⊗ₜ[ℚ] u))
    M.coevaluation_spec

/-- Tensoring by M on the left of evaluation and applying the unit isomorphism. -/
def tensorEvalRight (M : MHS U) (N : MHS V) : Hom ((M.tensor N.dual).tensor N) M :=
  (Hom.tensorUnitRight M).comp
    (((Hom.id M).tensor N.evaluation).comp (Hom.tensorAssoc M N.dual N))

/-- Tensoring by N∨ on the right of evaluation and applying the unit isomorphism. -/
def tensorEvalLeft (M : MHS U) (N : MHS V) : Hom (M.dual.tensor (M.tensor N.dual)) N.dual :=
  (Hom.tensorUnitLeft N.dual).comp
    ((M.evaluation.tensor (Hom.id N.dual)).comp (Hom.tensorAssocInv M.dual M N.dual))

theorem tensorEvalRight_apply (M : MHS U) (N : MHS V)
    (t : U ⊗[ℚ] Dual ℚ V) (φ : Dual ℚ U) (v : V) :
    φ (M.tensorEvalRight N (t ⊗ₜ[ℚ] v)) = M.tensorDual N t (φ ⊗ₜ[ℚ] v) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, ht, ht']
  | tmul u ψ =>
    change φ (ψ v • u) = φ u * ψ v
    rw [map_smul, smul_eq_mul, mul_comm]

theorem tensorEvalLeft_apply (M : MHS U) (N : MHS V)
    (t : U ⊗[ℚ] Dual ℚ V) (φ : Dual ℚ U) (v : V) :
    M.tensorEvalLeft N (φ ⊗ₜ[ℚ] t) v = M.tensorDual N t (φ ⊗ₜ[ℚ] v) := by
  induction t using TensorProduct.inductionOn with
  | add t t' ht ht' =>
    simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, ht, ht']
  | tmul u ψ => rfl

/-- Triangle identity on M. -/
@[simp] theorem coevaluation_evaluation (M : MHS U) :
    (M.tensorEvalRight M).comp ((M.coevaluation.tensor (Hom.id M)).comp
      (Hom.tensorUnitLeftInv M)) = Hom.id M := by
  apply Hom.ext
  apply LinearMap.ext
  intro u
  apply M.toDoubleDual_bijective.injective
  apply LinearMap.ext
  intro φ
  change φ (M.tensorEvalRight M (M.coevaluation 1 ⊗ₜ[ℚ] u)) = φ u
  rw [tensorEvalRight_apply, tensorDual_coevaluation, mul_one]

/-- Triangle identity on M∨. -/
@[simp] theorem evaluation_coevaluation (M : MHS U) :
    (M.tensorEvalLeft M).comp (((Hom.id M.dual).tensor M.coevaluation).comp
      (Hom.tensorUnitRightInv M.dual)) = Hom.id M.dual := by
  apply Hom.ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro u
  change M.tensorEvalLeft M (φ ⊗ₜ[ℚ] M.coevaluation 1) u = φ u
  rw [tensorEvalLeft_apply, tensorDual_coevaluation, mul_one]

/-- Naturality of the identification of M ⊗ N∨ with (M∨ ⊗ N)∨. -/
theorem tensorDual_natural {U' V' : Type*} [AddCommGroup U'] [Module ℚ U']
    [FiniteDimensional ℚ U'] [AddCommGroup V'] [Module ℚ V'] [FiniteDimensional ℚ V']
    {M' : MHS U'} {N' : MHS V'} (f : Hom M M') (g : Hom N' N) :
    (M'.tensorDual N').comp (f.tensor g.dual) =
      (f.dual.tensor g).dual.comp (M.tensorDual N) :=
  Hom.ext (TensorProduct.ext' fun _ _ => TensorProduct.ext' fun _ _ => rfl)

/-- Moving a morphism across coevaluation transposes it. -/
theorem coevaluation_natural (f : Hom M N) :
    (f.tensor (Hom.id M.dual)).comp M.coevaluation =
      ((Hom.id N).tensor f.dual).comp N.coevaluation := by
  have h : (N.tensorDual M).comp ((f.tensor (Hom.id M.dual)).comp M.coevaluation) =
      (N.tensorDual M).comp (((Hom.id N).tensor f.dual).comp N.coevaluation) := by
    have e := tensorDual_natural f (Hom.id M)
    rw [Hom.dual_id] at e
    rw [← Hom.comp_assoc, e, Hom.comp_assoc, coevaluation_spec,
      ← Hom.comp_assoc (N.tensorDual M), tensorDual_natural, Hom.comp_assoc,
      coevaluation_spec, Hom.dual_id]
    exact Hom.ext (LinearMap.ext fun _ => TensorProduct.ext' fun _ _ => rfl)
  simpa only [← Hom.comp_assoc, tensorDualInv_comp, Hom.id_comp] using
    congrArg (Hom.comp (N.tensorDualInv M)) h

end MHS
end StackMHS
