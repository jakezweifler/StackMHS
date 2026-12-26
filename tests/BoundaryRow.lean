import StackMHS.Boundary.Row

/-! Signed projector and row differential on a constant Tate diagram. -/

open CategoryTheory StackMHS StackMHS.Boundary

#check @BranchRow.projector_apply
#check @BranchRow.projector_range
#check @BranchRow.differential_apply
#check @BranchRow.term_pure
#check @BranchRow.homology_pure
#check @BranchRow.Hom.cochainsMap
#print axioms BranchRow.projector_idempotent
#print axioms BranchRow.projector_range
#print axioms BranchRow.isSub
#print axioms BranchRow.projection_inclusion
#print axioms BranchRow.inclusion_projection
#print axioms BranchRow.faceSum_mem
#print axioms BranchRow.faceSum_sq
#print axioms BranchRow.differential_apply
#print axioms BranchRow.differential_sq
#print axioms BranchRow.homology_pure
#print axioms BranchRow.Hom.projector_comm
#print axioms BranchRow.Hom.cochainsMap_comp

noncomputable section

namespace RowExample

def constant (m : ℤ) : BranchRow where
  obj _ := MHSCat.of (MHS.tate m)
  map _ := MHS.Hom.id (MHS.tate m)
  map_refl _ := rfl
  map_trans _ _ _ := rfl

variable (m : ℤ)

/-- An odd automorphism acts trivially on a constant coefficient object,
so its sign subspace is zero. -/
theorem no_oriented_edge : (constant m).alternating 2 = ⊥ := by
  apply bot_unique
  intro x hx
  have h := hx (Equiv.swap (0 : Fin 2) 1)
  rw [Branches.permSign_swap (by decide), neg_one_smul] at h
  have hz (a : ℚ) (ha : a = -a) : a = 0 := by linarith
  exact hz x h

/-- The projector is the identity on vertices. -/
example : (constant m).projector 1 = MHS.Hom.id _ := by
  apply MHS.Hom.ext
  apply LinearMap.ext
  intro x
  exact (constant m).projector_fixed (by
    rw [BranchRow.alternating_eq_top _ le_rfl]
    exact Submodule.mem_top)

/-- The differential at the augmentation is the identity on the underlying line. -/
example (x : (constant m).alternating 0) :
    ((constant m).differential 0 x).val = x.val := by
  rw [BranchRow.differential_apply]
  simp [Branches.faceSign]
  rfl

example (n : ℕ) : ((constant m).cochains.homology n).str.IsPure (-2 * m) :=
  (constant m).homology_pure (MHS.isPure_tate m)

#print axioms no_oriented_edge

end RowExample
