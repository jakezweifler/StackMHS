module

public import examples.FinitePair
public import StackMHS.Boundary.OpenCurve

/-!
# A smooth curve with n punctures

Let X be a smooth connected projective complex curve, D a finite closed
subscheme and U its complement. The boundary complex consists of the
points of D, augmented over the single component of X. Poincaré duality
pairs H¹(U) with H¹(X,D). The latter has W₀ = H⁰(D) / constants and
weight-one quotient H¹(X).

The genus convention is topological, b₁(X) = 2g. The calculation also
works for n = 0, with natural subtraction n − 1 = 0. No splitting of
the mixed Hodge structure is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Boundary
open scoped StackMHS.Betti

namespace StackMHS.Examples.PuncturedCurve

export Boundary.OpenCurve (curvePair pairing perfect boundaryEquiv boundaryIso weight_zero
  weightOneIso weight_one weight_two)
export Boundary.FinitePair (boundaryCohomology relativeOneIso)
export Betti.First (gradedComparison)

/-- Taking the dual and twisting by −1 reverses a comparison. -/
def dualTwist {A B : MHSCat.{0}} (e : A ≅ B) :
    MHSCat.of (B.str.dual.twist (-1)) ≅ MHSCat.of (A.str.dual.twist (-1)) :=
  MHS.dualTwist (-1) e

variable {D U X : SchFT ℂ} {b : D ⟶ X} {j : U ⟶ X}
  [Smooth X.π] [IsProjective X.π] (pair : SFT.TruePair b j)
  (dimX : ∀ x, X.π.rdim x = 1)

variable [PathConnectedSpace (points X)] [Finite (points D)]

include pair dimX in
/-- The three graded dimensions and the first Betti number of U. -/
theorem weights (g n : ℕ) (genus : finrank ℚ (HsingQ (TopCat.of (points X)) 1) = 2 * g)
    (punctures : Nat.card (points D) = n) :
    multiplicity U 0 = 0 ∧ multiplicity U 1 = 2 * g ∧ multiplicity U 2 = n - 1 ∧
      finrank ℚ (HsingQ (TopCat.of (points U)) 1) = 2 * g + (n - 1) := by
  have h₀ := (Betti.First.multiplicity_zero U).trans (weight_zero pair)
  have h₁ := (weight_one pair dimX).trans genus
  have h₂ := weight_two pair dimX
  rw [punctures] at h₂
  refine ⟨h₀, h₁, h₂, ?_⟩
  rw [Betti.First.finrank_eq_sum, h₀, h₁, h₂, zero_add]

end StackMHS.Examples.PuncturedCurve
