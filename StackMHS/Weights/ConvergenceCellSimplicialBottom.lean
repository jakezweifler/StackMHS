module

public import StackMHS.Weights.ConvergenceBottom
public import StackMHS.Weights.ConvergenceCellSimplicialRow

/-!
# Weight zero for a simplicial smooth quasi-projective scheme

Only the first n+2 levels need be smooth quasi-projective in order to
compute W₀Hⁿ using the alternating coface complex of H⁰. Positive rows
vanish after applying W₀ by the lower weight bound for a smooth
quasi-projective scheme. This proof does not assert that the unfiltered
spectral sequence degenerates at E₂.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open MHSCat

variable {K : Type} [Field K] [Geo.Mixed] {l n : ℕ} (s : K →+* ℂ)
  (Y : SimplicialObject (SchFT K))

/-- The columns after the final retained simplicial level vanish on E₁. -/
theorem isZero_firstPage_of_lt (p q : ℕ) (hp : l < p) :
    IsZero (((sequence s Y l).page 1).X (p, q)) := by
  let T := tower (l + 1) Y
  let := CellTower.nonnegativeRows s T (supported s Y _)
  exact (FiniteTower.isZero_column_of_ge (CellTower.spectralObject s T) (p := p)
    (by omega) (p + q)).of_iso (CellTower.firstPageIso s T (supported s Y _) p q)

/-- H⁰ is pure of weight zero for every scheme level. -/
theorem pureBottom (l : ℕ) : PureBottom (sequence s Y l) := by
  intro p
  by_cases hp : p ≤ l
  · apply isPure_of_iso (firstPageIso s Y p 0 hp).symm
    change (cellMHS (Cell.single (Y _⦋p⦌)) s 0).IsPure 0
    rw [cellMHS_zero_eq _ _ (fun _ => le_rfl)]
    exact MHS.isPure_tateSpace _ 0
  · exact isPure_of_isZero (isZero_firstPage_of_lt s Y p 0 (by omega)) _

variable (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
  (qp : ∀ p : ℕ, p ≤ l → IsQuasiProjective (Y _⦋p⦌).π)

include sm qp in
/-- Smooth quasi-projective levels have weights ≥ q in Hᵠ. -/
theorem positiveHigherRows : PositiveHigherRows (sequence s Y l) := by
  intro p q hq
  apply (isZero_weight_iff _ _).mp
  by_cases hp : p ≤ l
  · have := sm p hp
    have := qp p hp
    have hz := (isZero_weight_iff (MHSCat.of (cellMHS (Cell.single (Y _⦋p⦌)) s q)) 0).mpr
      (smoothQuasiProjective_lower s q (Y _⦋p⦌) 0 (by omega))
    exact hz.of_iso ((weight 0).mapIso (firstPageIso s Y p q hp))
  · exact (weight 0).map_isZero (isZero_firstPage_of_lt s Y p q (by omega))

include sm qp in
/-- Applying W₀ kills all differentials from d₂ onwards. -/
theorem weightZero_degeneration : DegeneratesAt (mapPages (weight 0) (sequence s Y l)) 2 :=
  bottom_degeneration (weight 0) (killsHigherRows_weightZero (positiveHigherRows s Y sm qp))

/-- Weight zero in degree n, computed without projectivity of the levels. -/
def smoothRowWeightZeroIso (h : n < l) :
    (row s Y 0).homology n ≅ (weight 0).obj (MHSCat.of (simplicialMHS s n Y)) :=
  rowHomologyIso s Y n 0 h ≪≫
    (abutment s Y h).bottomWeightZeroIso (pureBottom s Y l) (positiveHigherRows s Y sm qp)

/-- Rational version on the actual subspace of simplicial Betti cohomology. -/
def smoothRowWeightZeroEquiv (h : n < l) :
    ((MHSCat.forget.mapHomologicalComplex _).obj (row s Y 0)).homology n ≃ₗ[ℚ]
      (simplicialMHS s n Y).W 0 :=
  (mapHomologyIso MHSCat.forget (row s Y 0) n ≪≫
    MHSCat.forget.mapIso (smoothRowWeightZeroIso s Y sm qp h)).toLinearEquiv

end StackMHS.Weights.SimplicialTower
