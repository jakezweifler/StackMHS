module

public import StackMHS.Weights.ConvergenceMixed
public import StackMHS.Weights.ConvergenceCellWeight

/-!
# Restriction kernels for mixed cell towers

For a finite tower in which the E₁ row j has weights in [j,2j], the
kernel of restriction to stage n−q in total degree n lies between W_q
and W_{2q}. In particular it is W₀ at q = 0.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti

namespace StackMHS.Weights.CellTower

open FiniteTower

variable {K : Type} [Field K] [Geo.Mixed] {l n q : ℕ}
  (s : K →+* ℂ) (T : Fin (l + 1) ⥤ (Cell (SchFT K))ᵒᵖ)
  (hs : Supported s T) (ha : StartsAcyclic s T)

/-- The restriction kernel is an actual term of the abutment filtration. -/
theorem ker_restrict_eq_step (n q : ℕ) :
    LinearMap.ker (restrict s T n (n - q)) = LinearMap.range
      (MHSCat.hom ((abutment s T hs ha n).filtration.ι.app (q + 1))).toLinearMap := by
  rw [ker_restrict, step_range]
  have hc : cut l (n - (q : ℤ)) = rowCut l n (q + 1) := congrArg (cut l) (by omega)
  rw [hc]
  rfl

variable (h : RowBounds (sequence s T hs))

include ha h in
theorem ker_restrict_bounds (hq : q ≤ n) :
    (last T).W s ℚ n q ≤ LinearMap.ker (restrict s T n (n - q)) ∧
      LinearMap.ker (restrict s T n (n - q)) ≤ (last T).W s ℚ n (2 * q) := by
  rw [ker_restrict_eq_step s T hs ha]
  exact ⟨(abutment s T hs ha n).weight_le_range h hq, (abutment s T hs ha n).range_le_weight h hq⟩

include ha h in
theorem weightZero_eq_ker (n : ℕ) :
    (last T).W s ℚ n 0 = LinearMap.ker (restrict s T n n) := by
  have e := ker_restrict_bounds s T hs ha h (Nat.zero_le n)
  simp only [Nat.cast_zero, mul_zero] at e
  exact le_antisymm e.1 e.2

end StackMHS.Weights.CellTower
