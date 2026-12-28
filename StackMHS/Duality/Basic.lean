module

public import StackMHS.Descent.Basic
public import StackMHS.Duality.Poincare
public import StackMHS.Duality.Filtered

/-!
# Poincaré duality for schemes

For smooth compactifiable schemes of pure dimension d, the trace of cup
product gives a perfect pairing between H^r and H_c^m for r + m = 2d.
The pairing is a morphism of mixed Hodge structures into ℚ(−d).
Naturality under isomorphisms allows passage to finite group invariants.
-/

@[expose] public noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti

/-- The usual single-degree form, including degrees outside the cohomological range. -/
def poincareDuality {K : Type} [Field K] (s : K →+* ℂ) (U : SchFT K)
    [Nonempty (Compactification U)] [Smooth U.π] (d : ℕ)
    (hd : ∀ x : U.X, U.π.rdim x = d) (r : ℤ) :
    cohom ℚ (U.pt (Sp.pt s)) r ≃ₗ[ℚ] Module.Dual ℚ (compactSupport s (2 * (d : ℤ) - r) U) :=
  poincareEquiv s U (by omega) hd

end StackMHS.Betti
