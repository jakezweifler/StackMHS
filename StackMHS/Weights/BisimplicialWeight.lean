module

public import StackMHS.Weights.BisimplicialBottom
public import StackMHS.Weights.BisimplicialRow
public import StackMHS.Boundary.FiniteClosedDescentMHS

/-!
# Weight zero of stable bisimplicial Betti cohomology

For rows with no positive cohomology in weight zero, take the alternating
coface complex of their H⁰ groups. Its cohomology recovers the entire W₀
of the stable totalization. No purity hypothesis is made on any higher row.
A rowwise finite unramified Čech resolution, with the directions exchanged
by signed transposition, therefore computes weight zero of its base.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

namespace StackMHS.Weights.BisimplicialTower

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ)
  (Y : SimplicialObject (SimplicialObject (SchFT K))) (n : ℕ)

theorem pure_bottom :
    (((sequence s Y (n + 1) (n + 1)).page 1).X (n, 0)).str.IsPure 0 := by
  apply isPure_of_iso (firstPageIso s Y (n + 1) n 0 (Nat.le_succ n) (by omega)).symm
  change (simplicialMHS s 0 (Y _⦋n⦌)).IsPure 0
  rw [simplicial_zero_eq]
  exact MHS.isPure_tateSpace _ 0

variable (vanish : ∀ p q : ℕ, 0 < q → (simplicialMHS s q (Y _⦋p⦌)).W 0 = ⊥)

include vanish in
/-- Only degrees below the inner cutoff occur on the two relevant diagonals. -/
theorem killsAboveBottom :
    KillsAboveBottom (weight 0) (sequence s Y (n + 1) (n + 1)) n := by
  intro p q hq hle _
  have hz := (isZero_weight_iff (MHSCat.of (simplicialMHS s q (Y _⦋p⦌))) 0).mpr
    (vanish p q hq)
  exact hz.of_iso ((weight 0).mapIso (firstPageIso s Y (n + 1) p q (by omega) (by omega)))

/-- Stable W₀ of a bisimplicial scheme, in mixed Hodge structures. -/
def weightZeroIso :
    (row s Y 0).homology n ≅ (weight 0).obj ((bisimplicialFunctor s n).obj (op Y)) :=
  rowHomologyIso s Y (n + 1) n 0 (Nat.lt_succ_self n) (Nat.succ_pos n) ≪≫
    pureWeightIso (MHSCat.isPure_homology _ _ (pure_bottom s Y n)) ≪≫
    (abutment s Y (n + 1) (Nat.lt_succ_self n) (Nat.lt_succ_self n)).bottomIsoOfRange
      (weight 0) (killsAboveBottom s Y n vanish)

/-- Rational comparison with the actual subspace of stable Betti cohomology. -/
def weightZeroEquiv :
    ((MHSCat.forget.mapHomologicalComplex _).obj (row s Y 0)).homology n ≃ₗ[ℚ]
      (bisimplicialMHS s n Y).W 0 :=
  (mapHomologyIso MHSCat.forget (row s Y 0) n ≪≫
    MHSCat.forget.mapIso (weightZeroIso s Y n vanish)).toLinearEquiv

section Descent

variable (p : SimplicialObject (Arrow (SchFT K)))
  [∀ i : ℕ, IsFinite (p _⦋i⦌).hom.hom] [∀ i : ℕ, Unramified (p _⦋i⦌).hom.hom]
  [∀ i : ℕ, Surjective (p _⦋i⦌).hom.hom]

/-- First index counts Čech simplices. Inner direction is that of the original base. -/
abbrev resolution := (p ⋙ SimplicialObject.cechNerve).flip

variable (vanishRows : ∀ j q : ℕ, 0 < q →
  (simplicialMHS s q ((resolution p) _⦋j⦌)).W 0 = ⊥)

/-- Pull back the calculation by signed transposition and finite descent. -/
def rowsWeightZeroIso :
    (row s (resolution p) 0).homology n ≅
      (weight 0).obj ((simplicialFunctor s n).obj (op (p ⋙ Arrow.rightFunc))) :=
  weightZeroIso s (resolution p) n vanishRows ≪≫
    (weight 0).mapIso (transposeIso s n (p ⋙ SimplicialObject.cechNerve) ≪≫
      (Boundary.FiniteClosedDescent.rowsIso s n p).symm)

/-- The resulting isomorphism for the actual stable rational cohomology group. -/
def rowsWeightZeroEquiv :
    ((MHSCat.forget.mapHomologicalComplex _).obj (row s (resolution p) 0)).homology n ≃ₗ[ℚ]
      (simplicialMHS s n (p ⋙ Arrow.rightFunc)).W 0 :=
  (mapHomologyIso MHSCat.forget (row s (resolution p) 0) n ≪≫
    MHSCat.forget.mapIso (rowsWeightZeroIso s n p vanishRows)).toLinearEquiv

end Descent

end StackMHS.Weights.BisimplicialTower
