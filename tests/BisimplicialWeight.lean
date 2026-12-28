module

import StackMHS.Weights.BisimplicialWeight
import StackMHS.Hodge.ComponentEqualizerRow

/-! The spectral sequence of an actual bisimplicial scheme and its W₀ abutment. -/

open AlgebraicGeometry CategoryTheory Opposite StackMHS StackMHS.Betti
open StackMHS.Weights StackMHS.Weights.BisimplicialTower
open scoped Simplicial

#check @firstPageIso
#check @firstPage_d
#check @abutment
#check @weightZeroIso
#check @rowsWeightZeroEquiv

#print axioms KillsAboveBottom.incoming
#print axioms KillsAboveBottom.stableIso
#print axioms Abutment.bottomIsoOfRange
#print axioms singleShiftIso
#print axioms expand_shift
#print axioms column_exact
#print axioms column_delta
#print axioms qiso_column
#print axioms connecting_column
#print axioms supported
#print axioms startsAcyclic
#print axioms firstTruncated
#print axioms firstPageIso
#print axioms rectangleIso
#print axioms abutment
#print axioms row_d
#print axioms levelIso_inv_connecting
#print axioms firstPage_d
#print axioms rowHomologyIso
#print axioms pure_bottom
#print axioms killsAboveBottom
#print axioms weightZeroIso
#print axioms weightZeroEquiv
#print axioms rowsWeightZeroIso
#print axioms rowsWeightZeroEquiv

noncomputable section

variable (p : SimplicialObject (Arrow (SchFT ℂ)))
  [∀ i : ℕ, IsFinite (p _⦋i⦌).hom.hom] [∀ i : ℕ, Unramified (p _⦋i⦌).hom.hom]
  [∀ i : ℕ, Surjective (p _⦋i⦌).hom.hom]

/-- The coequalizer component complex, including the signed interchange of directions. -/
example (n : ℕ) (vanish : ∀ i q : ℕ, 0 < q →
    (simplicialMHS (RingHom.id ℂ) q ((resolution p) _⦋i⦌)).W 0 = ⊥) :
    (ComponentEqualizer.cochains (resolution p)).homology n ≃ₗ[ℚ]
      (simplicialMHS (RingHom.id ℂ) n (p ⋙ Arrow.rightFunc)).W 0 :=
  (HomologicalComplex.homologyMapIso (ComponentEqualizer.rowIso (resolution p)) n).symm.toLinearEquiv.trans
    (rowsWeightZeroEquiv (RingHom.id ℂ) n p vanish)
