module

public import StackMHS.Duality.Filtered

/-!
# Perfect duality for a fixed proper pair

The pairing on a smooth open and the relative group of its compactification
is perfect before any comparison of different compactifications.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) {U X D : SchFT K}
    {b : D ⟶ X} {j : U ⟶ X} {d : ℕ} {r m : ℤ}
    (P : SFT.PDPair b j d) (h : r + m = 2 * (d : ℤ))

/-- Perfectness on a fixed proper pair, with no choice of compact support model. -/
theorem relativePoincareMHS_perfect :
    (TensorProduct.curry (relativePoincareMHS s P h).toLinearMap).IsPerfPair := by
  have he : TensorProduct.curry (relativePoincareMHS s P h).toLinearMap =
      dualPair (R := ℚ) (b.an (Sp.pt s)) (j.an (Sp.pt s)) d h :=
    LinearMap.ext fun x => LinearMap.ext fun y => relativePoincareMHS_apply s P h x y
  rw [he]
  exact ((P.compactPair (Sp.pt s)).isInverse ℚ
    (X.mvFinite (Sp.pt s)) (D.mvFinite (Sp.pt s)) h).isPerfPair

end StackMHS.Betti
