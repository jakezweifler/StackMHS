import StackMHS.Weights.Abutment

/-! Re-run with `lake env lean tests/Abutment.lean`. -/

open CategoryTheory CategoryTheory.Limits
open StackMHS StackMHS.MHSCat StackMHS.Weights

#print Abutment
#check @Abutment.extractIso
#check @Abutment.weightZeroIso
#check @Abutment.grWeightIso
#check @Abutment.weightZeroEquiv
#check @Abutment.weightZeroEquiv_naturality
#print axioms mapSpectralSequence
#print axioms mapSpectralSequenceNatTrans
#print axioms degeneratesAt_map_iff
#print axioms isZero_weightZero_off_row
#print axioms diagonalStepIso
#print axioms Abutment.extractIso_naturality
#print axioms Abutment.weightZeroIso_naturality
#print axioms Abutment.grWeightIso_naturality
#print axioms Abutment.weightZeroEquiv_naturality
#print axioms Abutment.weight_zero_below
#print axioms Abutment.grWeight_zero_outside
#print axioms Abutment.weight_top_above

noncomputable section

universe u

variable {E : CohomologicalSpectralSequenceNat MHSCat.{u} 1} {n : ℕ} {H : MHSCat.{u}}
  (A : Abutment E n H) (h : PureRows E)

example : DegeneratesAt (mapPages MHSCat.forget E) 2 :=
  (firstQuadrant_degeneration E h).map MHSCat.forget

example (i j : ℕ) (hj : 0 < j) : IsZero (((mapPages (weight 0) E).page 1).X (i, j)) :=
  isZero_weightZero_off_row E h (i, j) hj 1

example : ((MHSCat.forget.mapHomologicalComplex _).obj (E.page 1)).homology (n, 0) ≃ₗ[ℚ]
    H.str.W 0 := A.weightZeroEquiv h

example : (E.page 1).homology (0, n) ≅ (grWeight n).obj H := by
  simpa only [diagonal, Nat.sub_self] using A.grWeightIso h n le_rfl

include A h in
example : H.str.W (-1) = ⊥ ∧ H.str.W n = ⊤ :=
  ⟨A.weight_zero_below h _ (by decide), A.weight_top_above h _ le_rfl⟩
