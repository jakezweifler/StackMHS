import StackMHS.Hodge.HodgeClasses

/-! Run via `lake env lean tests/HodgeClasses.lean`. -/

open StackMHS StackMHS.MHS
open scoped TensorProduct

#check @MHS.mem_hodgeClasses
#check @MHS.tateHomEquivHodgeClasses
#check @MHS.homEquivHodgeClasses
#check @MHS.hom_iff_mem_hodgeClasses
#check @MHSCat.homEquivHodgeClasses

#print axioms MHS.tateHomEquivHodgeClasses
#print axioms MHS.mem_G_of_mem_hodgeClasses
#print axioms Hom.map_hodgeClasses
#print axioms Hom.dualTensorHom_homClass
#print axioms Hom.ofTensorClass_toLinearMap
#print axioms MHS.homEquivHodgeClasses
#print axioms MHS.hom_iff_mem_hodgeClasses
#print axioms MHSCat.homEquivHodgeClasses
#print axioms MHS.hodgeClasses_tate
#print axioms MHS.IsPure.hodgeClasses_eq_bot

example : (1 : ℚ) ∈ (tate 0).hodgeClasses := by simp

example : (1 : ℚ) ∉ (tate (-1)).hodgeClasses := by simp [hodgeClasses_tate]

example : (1 : ℚ) ∉ (tate 1).hodgeClasses := by simp [hodgeClasses_tate]

example : (1 : ℚ) ∈ ((tate (-1)).twist 1).hodgeClasses := by
  rw [mem_hodgeClasses_twist]
  simp

example : (dualTensorHomEquiv ℚ ℚ ℚ).symm LinearMap.id ∉
    ((tate 0).dual.tensor (tate (-1))).hodgeClasses := by
  rw [← hom_iff_mem_hodgeClasses, tate_hom_iff]
  simp
  intro h
  exact one_ne_zero (show (1 : ℚ) = 0 from DFunLike.congr_fun h 1)

variable {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]

example (M : MHS U) : (dualTensorHomEquiv ℚ U U).symm LinearMap.id ∈
    (M.dual.tensor M).hodgeClasses :=
  (hom_iff_mem_hodgeClasses M M _).mp ⟨Hom.id M, rfl⟩
