/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Comparison.lean,
Git blob 944624d8ef875863541d9965e27d2da8f630eae3.
-/
module

public import StackMHS.Betti.Classical.Quotient
public import StackMHS.Betti.Classical.Simplex

/-! # The classical singular complex and the Betti cohomology used by StackMHS -/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence

namespace StackMHS.Singular

universe u

/-- In every degree, a homeomorphism with a small space identifies the classical
mathlib construction with the Betti port's cohomology. The homeomorphism may
cross universes, as it must for the isomorphism classes of a large groupoid. -/
def bettiEquiv {X : TopCat.{u}} {Y : Type} [TopologicalSpace Y] (h : X ≃ₜ Y) (k : ℕ) :
    HsingQ X k ≃ₗ[ℚ] Betti.cohom ℚ Y (k : ℤ) :=
  CochainComparison.equiv (singularCochains (ModuleCat.of ℚ (ULift.{u} ℚ)) X)
    (Betti.cochain ℚ Y) (bettiEval h) (bettiEval_d h)
    (inferInstanceAs (Subsingleton ((Betti.SS.cochain ℚ (Betti.sing Y)).E (.negSucc 0)))) k

/-- On the same space no comparison hypothesis is needed. -/
def cohomEquiv (X : TopCat.{0}) (k : ℕ) :
    HsingQ X k ≃ₗ[ℚ] Betti.cohom ℚ X (k : ℤ) :=
  bettiEquiv (X := X) (.refl X) k

end StackMHS.Singular
