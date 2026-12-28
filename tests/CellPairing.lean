module

import StackMHS.Duality.CellPairing
import StackMHS.Hodge.Pairing

open AlgebraicGeometry OAI.NumberTheory.Transcendence StackMHS StackMHS.Betti
open scoped TensorProduct

#check @cellPairing_baseChange
#check @cellTatePairing
#print axioms cellPairing_baseChange
#print axioms cellTatePairing
#print axioms cellTatePairing_apply

variable {K : Type} [Field K] (s : K →+* ℂ) (X Y : Cell (SchFT K))
    (r m : ℤ) (d : ℕ)
    (p : X.HB (Sp.pt s) ℚ r →ₗ[ℚ] Y.HB (Sp.pt s) ℚ m →ₗ[ℚ] ℚ)
    (q : X.HB (Sp.pt s) ℂ r →ₗ[ℂ] Y.HB (Sp.pt s) ℂ m →ₗ[ℂ] ℂ)
    (hc : ∀ x y, q (X.castB (Sp.pt s) r ℚ ℂ x) (Y.castB (Sp.pt s) m ℚ ℂ y) =
      algebraMap ℚ ℂ (p x y))
    (hw : ∀ i j : ℤ, i + j < 2 * (d : ℤ) →
      ∀ x ∈ X.W s ℂ r i, ∀ y ∈ Y.W s ℂ m j, q x y = 0)
    (hf : ∀ i j : ℤ, (d : ℤ) < i + j →
      ∀ x ∈ X.F s r i, ∀ y ∈ Y.F s m j, q x y = 0)

example :
    TensorProduct.curry (cellTatePairing s X Y r m d p q hc hw hf).toLinearMap = p := rfl

include hc hw hf in
/-- For a perfect rational pairing the annihilator of weight zero is the
penultimate weight, using the geometric rational weight steps of the cells. -/
example (hp : p.IsPerfPair) (x : X.HB (Sp.pt s) ℚ r) :
    x ∈ X.W s ℚ r (2 * (d : ℤ) - 1) ↔ ∀ y ∈ Y.W s ℚ m 0, p x y = 0 :=
  (cellTatePairing s X Y r m d p q hc hw hf).mem_weight_iff_pairing_zero hp
    (i := 2 * (d : ℤ) - 1) (j := 0) (by omega) x
