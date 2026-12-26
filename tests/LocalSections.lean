import StackMHS.Descent.LocalSections
import StackMHS.Betti.Singular.Turn

/-! Run via `lake env lean tests/LocalSections.lean`. -/

open CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialCell StackMHS.Descent.SimplicialBetti
open StackMHS.Descent.LocalSections

#check @bijective_totalMap
#check @CechRows.rowExact
#check @pull_kernel_acyclic
#check @descent
#check @ofLocalHomeomorph
#check @pullS_eq_transfer
#print axioms reduce_total
#print axioms bijective_totalMap
#print axioms bijective_comparisonS
#print axioms CechRows.prepend_face_succ
#print axioms CechRows.row_succ
#print axioms CechRows.rowExact
#print axioms solve_pull_zero
#print axioms pull_kernel_acyclic
#print axioms edgeKernelAcyclic
#print axioms bijective_comparison
#print axioms descent
#print axioms ofLocalHomeomorph
#print axioms comparison_natural
#print axioms descent_symm_natural
#print axioms pullS_eq_of_right_eq
#print axioms transfer_trans
#print axioms pullS_eq_transfer

noncomputable section

/-- The exponential covering of the punctured plane need not be split
to compute its cohomology by Čech descent. -/
example (a : ℤ) :
    Function.Bijective (comparison (TopCat.ofHom cexp) ℚ a) :=
  (ofLocalHomeomorph _ ℚ a cexp_surjective cexp_cover.isLocalHomeomorph).bijective

/-- A nonzero degree-one class on the nerve of the exponential covering.
Indeed, a generator of its integral H¹ is given by winding number. -/
def expH1 :
    ℤ ≃+ HS (𝟭 TopCat) ℤ (CechZero.nerve (TopCat.ofHom cexp)) 1 :=
  windClass.trans (ofLocalHomeomorph (TopCat.ofHom cexp) ℤ 1 cexp_surjective
    cexp_cover.isLocalHomeomorph).toAddEquiv

example : expH1 1 ≠ 0 := expH1.map_ne_zero_iff.mpr one_ne_zero
#print axioms expH1

/-- The map used for local descent agrees with the map for a split cover. -/
example {E B : TopCat.{0}} (p : E ⟶ B) (s : SplitEpi p) (a : ℤ) (x : cohom ℚ B a) :
    comparison p ℚ a x = splitCechEquivS (𝟭 TopCat) ℚ a (Arrow.mk p) s x := rfl

end
