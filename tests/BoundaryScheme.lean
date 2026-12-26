import StackMHS.Boundary.GeometricRow

/-! Tests of the signed Betti row for separated finite-type schemes. -/

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary OAI.NumberTheory.Transcendence

#check @SFTBranches.finite_components
#check @SFTBranches.h0Row_homology_pure
#check @SFTBranches.h0Iso_comm
#check @SFTBranches.dualIso_generator
#check @SFTBranches.Hom.dualIso_naturality
#check @SFTBranches.geometric_differential
#check @SFTBranches.geometric_term_pure
#check @SFTBranches.geometric_homology_pure
#check @SFTBranches.geometric_zero_pure
#check @SFTBranches.geometricDualIso_generator
#check @SFTBranches.Hom.geometricDualIso_naturality
#print axioms SFTBranches.finite_components
#print axioms SFTBranches.h0Row_homology_pure
#print axioms SFTBranches.h0Iso
#print axioms SFTBranches.h0Iso_comm
#print axioms SFTBranches.singularIso
#print axioms SFTBranches.dualIso_generator
#print axioms SFTBranches.Hom.rowMap_comp
#print axioms SFTBranches.Hom.dualIso_naturality
#print axioms SFTBranches.geometric_differential
#print axioms SFTBranches.geometric_term_pure
#print axioms SFTBranches.geometric_homology_pure
#print axioms SFTBranches.geometric_zero_pure
#print axioms SFTBranches.geometricZeroIso
#print axioms SFTBranches.geometricDualIso_generator
#print axioms SFTBranches.Hom.geometricDualIso_naturality

noncomputable section

namespace SchemeRowTest

variable {S : Scheme.{0}} (s : S.pt ℂ)

/-- Constant diagram at the base scheme. -/
def point (S : Scheme.{0}) : SFTBranches S where
  level _ := SFT.base S
  pull _ := 𝟙 _
  pull_refl _ := rfl
  pull_trans _ _ := Category.id_comp _

/-- The ordinary Betti unit in degree zero of the augmentation. -/
def unit : ((point S).h0Row s).alternating 0 :=
  ⟨Cell.unitB s ℚ 1, by rw [BranchRow.alternating_eq_top _ (by decide)]; exact Submodule.mem_top⟩

/-- The augmentation differential is genuinely nonzero in the geometric
cochain model. On the unit class it has value one at the base point. -/
theorem unit_differential :
    Betti.value (SFT.basePt s)
      (Cell.singleB s ℚ 0 (SFT.base S) ((((point S).h0Row s).differential 0 (unit s)).val)) = 1 := by
  let X := point S
  have h : (X.h0Row s).faceSum 0 (unit s).val = (unit s).val := by
    rw [BranchRow.faceSum_apply, Fin.sum_univ_one]
    simp only [Branches.faceSign, Fin.val_zero, pow_zero, one_smul]
    change Cell.pullB s ℚ 0 (Cell.singleMap (𝟙 (SFT.base S))) (unit s).val = _
    rw [Cell.singleMap_id, Cell.pullB, Cell.pullS_id]
    rfl
  have hd : ((X.h0Row s).differential 0 (unit s)).val = Cell.unitB s ℚ 1 := h
  change Betti.value (SFT.basePt s) (Cell.singleB s ℚ 0 (SFT.base S)
    (((X.h0Row s).differential 0 (unit s)).val)) = _
  rw [hd, Cell.singleB_unitB, Betti.value_constClass]

#print axioms unit_differential

end SchemeRowTest
