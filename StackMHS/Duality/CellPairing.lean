module

public import StackMHS.Geometry.Mixed
public import StackMHS.Hodge.Cell
public import StackMHS.Hodge.Tensor

/-!
# Descent of a Betti pairing to a Tate-valued morphism

When the complex pairing commutes with change of coefficients, its vanishing
below weight 2d descends to the rational weight filtration. Its vanishing above
Hodge level d transfers to the complexification of the rational tensor product.
Together these give a morphism into ℚ(−d).
-/

@[expose] public noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (X Y : Cell (SchFT K))
    (r m : ℤ) (d : ℕ)
    (p : X.HB (Sp.pt s) ℚ r →ₗ[ℚ] Y.HB (Sp.pt s) ℚ m →ₗ[ℚ] ℚ)
    (q : X.HB (Sp.pt s) ℂ r →ₗ[ℂ] Y.HB (Sp.pt s) ℂ m →ₗ[ℂ] ℂ)
    (hc : ∀ x y, q (X.castB (Sp.pt s) r ℚ ℂ x) (Y.castB (Sp.pt s) m ℚ ℂ y) =
      algebraMap ℚ ℂ (p x y))

include hc in
/-- Compatibility on rational inputs determines the pairing on complexifications. -/
theorem cellPairing_baseChange (x : ℂ ⊗[ℚ] X.HB (Sp.pt s) ℚ r)
    (y : ℂ ⊗[ℚ] Y.HB (Sp.pt s) ℚ m) :
    TensorProduct.rid ℚ ℂ ((TensorProduct.lift p).baseChange ℂ (tmulC _ _ x y)) =
      q (complexifyHB X (Sp.pt s) r x) (complexifyHB Y (Sp.pt s) m y) := by
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a u =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul b v =>
      rw [tmulC_tmul, LinearMap.baseChange_tmul, TensorProduct.lift.tmul,
        TensorProduct.rid_tmul, complexifyHB_tmul, complexifyHB_tmul,
        map_smul q, LinearMap.smul_apply, map_smul, hc, Rat.smul_def,
        smul_eq_mul, smul_eq_mul, mul_comm _ (a * b), mul_assoc]
      simp

variable (hw : ∀ i j : ℤ, i + j < 2 * (d : ℤ) →
      ∀ x ∈ X.W s ℂ r i, ∀ y ∈ Y.W s ℂ m j, q x y = 0)
    (hf : ∀ i j : ℤ, (d : ℤ) < i + j →
      ∀ x ∈ X.F s r i, ∀ y ∈ Y.F s m j, q x y = 0)

/-- Lift the rational pairing to mixed Hodge structures using the two
orthogonality conditions on the complex Betti groups. -/
def cellTatePairing :
    MHS.Hom ((cellMHS X s r).tensor (cellMHS Y s m)) (MHS.tate (-(d : ℤ))) :=
  MHS.Hom.ofTensor (TensorProduct.lift p) (by
    intro i j x y hx hy
    rw [MHS.tate_W]
    split
    · exact Submodule.mem_top
    rw [Submodule.mem_bot, TensorProduct.lift.tmul]
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero, ← hc]
    exact hw i j (by omega) _ (Cell.castB_mem_W hx) _ (Cell.castB_mem_W hy)) (by
    intro i j x y hx hy
    rw [MHS.tate_F]
    split
    · exact Submodule.mem_top
    rw [Submodule.mem_bot, ← (TensorProduct.rid ℚ ℂ).injective.eq_iff, map_zero,
      cellPairing_baseChange s X Y r m p q hc]
    exact hf i j (by omega) _ hx _ hy)

@[simp] theorem cellTatePairing_apply (x y) :
    cellTatePairing s X Y r m d p q hc hw hf (x ⊗ₜ[ℚ] y) = p x y := rfl

end StackMHS.Betti
