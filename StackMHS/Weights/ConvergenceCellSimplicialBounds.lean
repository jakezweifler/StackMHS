module

public import StackMHS.Weights.ConvergenceCellBounds
public import StackMHS.Weights.ConvergenceCellSimplicialNaturality

/-!
# Mixed weights for levelwise smooth quasi-projective schemes

The spectral sequence of the truncation through simplicial degree l has
weights in [q,2q] on every page at position (p,q). Only smoothness and
quasi-projectivity of levels through l are needed. In total degree n < l
we relate the intrinsic weight filtration to restriction to the first
n−k levels. The restriction is defined on the stable Betti model itself.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell StackMHS.Descent.SimplicialBetti
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

variable {K : Type} [Field K] {l n k : ℕ} (s : K →+* ℂ)
  {X : SimplicialObject (SchFT K)} (Y : SimplicialObject (SchFT K))

/-- Restrict stable Hⁿ to the first n−k levels. At k ≥ n this is the
unique map to cohomology of the empty cell. -/
abbrev restriction (n k : ℕ) :
    HB (Sp.pt s) ℚ Y n →ₗ[ℚ] (partialCell Y (n - k)).HB (Sp.pt s) ℚ n :=
  Cell.pullB (Sp.pt s) ℚ n (inc Y (show n - k ≤ stableLevel 0 n + 1 by
    unfold stableLevel
    omega))

/-- Naturality of restriction, including the initial zero stage. -/
theorem restriction_naturality (f : X ⟶ Y) (n k : ℕ) :
    (restriction s X n k).comp (pullB (Sp.pt s) ℚ n f) =
      (Cell.pullB (Sp.pt s) ℚ n (atStage f (n - k))).comp (restriction s Y n k) := by
  let e : n - k ≤ stableLevel 0 n + 1 := by unfold stableLevel; omega
  let F := SFT.anFunctor (Sp.pt s)
  change (Cell.pullS F ℚ n (inc X e)).comp (Cell.pullS F ℚ n (atStage f (stableLevel 0 n + 1))) =
    (Cell.pullS F ℚ n (atStage f (n - k))).comp (Cell.pullS F ℚ n (inc Y e))
  rw [← Cell.pullS_comp, ← Cell.pullS_comp, inc_naturality]

/-- The clamped index in the canonical tower recovers the stated truncation. -/
theorem ker_restriction (hk : k ≤ n) :
    LinearMap.ker (restriction s Y n k) =
      LinearMap.ker (CellTower.restrict s (tower (stableLevel 0 n + 1) Y) n (n - k)) := by
  have e (p : ℕ) (hp : p = n - k) (h : p ≤ stableLevel 0 n + 1) :
      LinearMap.ker (restriction s Y n k) =
        LinearMap.ker (Cell.pullB (Sp.pt s) ℚ n (inc Y h)) := by
    subst p
    rfl
  apply e (count (FiniteTower.cut (stableLevel 0 n + 1) ((n : ℤ) - k))) _
    (count_antitone (leOfHom (FiniteTower.lower _)))
  rw [← Nat.cast_sub hk]
  exact count_cut _ (by unfold stableLevel; omega)

variable [Geo.Mixed]
  (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
  (qp : ∀ p : ℕ, p ≤ l → IsQuasiProjective (Y _⦋p⦌).π)

include sm qp in
/-- Both weight bounds on a smooth quasi-projective scheme give the
corresponding bounds on the first page. -/
theorem rowBounds : RowBounds (sequence s Y l) := by
  intro p q
  by_cases hp : p ≤ l
  · have := sm p hp
    have := qp p hp
    have h : WeightsBetween (MHSCat.of (cellMHS (Cell.single (Y _⦋p⦌)) s q))
        q (2 * (q : ℤ)) :=
      WeightsBetween.of_bounds (smoothQuasiProjective_lower s q _ _ (by omega))
        (scheme_upper s q _ _ le_rfl)
    exact h.of_iso (firstPageIso s Y p q hp)
  · exact WeightsBetween.of_isZero (isZero_firstPage_of_lt s Y p q (by omega))

include sm qp in
theorem page_bounds (r : ℤ) (hr : 1 ≤ r) (p q : ℕ) :
    WeightsBetween (((sequence s Y l).page r hr).X (p, q)) q (2 * (q : ℤ)) :=
  (rowBounds s Y sm qp).page r hr (p, q)

include sm qp in
theorem grWeight_degeneration (k : ℕ) :
    DegeneratesAt (mapPages (MHSCat.grWeight k) (sequence s Y l)) (k / 2 + 2) :=
  (rowBounds s Y sm qp).grWeight_degenerates k

include sm qp in
theorem weight_degeneration (k : ℕ) :
    DegeneratesAt (mapPages (MHSCat.weight k) (sequence s Y l)) (k / 2 + 2) :=
  (rowBounds s Y sm qp).weight_degenerates k

variable (h : n < l)

include sm qp h in
/-- A class of weight ≤ k restricts to zero on the first n−k levels.
Conversely any class vanishing there has weight ≤ 2k. -/
theorem ker_restriction_bounds (hk : k ≤ n) :
    (simplicialMHS s n Y).W k ≤ LinearMap.ker (restriction s Y n k) ∧
      LinearMap.ker (restriction s Y n k) ≤ (simplicialMHS s n Y).W (2 * k) := by
  have he : stableLevel 0 n ≤ l := stableLevel_le.mpr (by omega)
  have hrows := rowBounds s Y (fun p (hp : p ≤ stableLevel 0 n) => sm p (hp.trans he))
    (fun p hp => qp p (hp.trans he))
  rw [ker_restriction s Y hk]
  exact CellTower.ker_restrict_bounds s (tower (stableLevel 0 n + 1) Y)
    (supported s Y _) (startsAcyclic s Y _) hrows hk

include sm qp h in
/-- The equality for W₀ holds without projectivity or degeneration of the
unfiltered spectral sequence. -/
theorem weightZero_eq_ker :
    (simplicialMHS s n Y).W 0 = LinearMap.ker (restriction s Y n 0) := by
  have e := ker_restriction_bounds s Y sm qp h (Nat.zero_le n)
  simp only [Nat.cast_zero, mul_zero] at e
  exact le_antisymm e.1 e.2

end StackMHS.Weights.SimplicialTower
