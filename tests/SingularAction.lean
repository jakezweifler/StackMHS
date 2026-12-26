module

import StackMHS.Hodge.CompactAction
import StackMHS.Geometry.Mixed

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Betti
open OAI.NumberTheory.Transcendence

#check @Betti.singularAction
#check @Betti.singularAction_mem
#check @Betti.compactAction
#check @Betti.compactAction_mem
#print axioms StackMHS.rationalAverage_eq
#print axioms StackMHS.rationalAverage_mem
#print axioms StackMHS.rationalAverage_fixed
#print axioms StackMHS.rationalAverage_range
#print axioms MHS.invariantProjector_toLinearMap
#print axioms MHS.isSub_invariants
#print axioms Betti.singularAction
#print axioms Betti.singularAction_mem
#print axioms Betti.singularAction_isSub
#print axioms Betti.action_isIso
#print axioms Betti.action_isProper
#print axioms Betti.compactAction
#print axioms Betti.compactAction_mem
#print axioms Betti.compactAction_isSub

namespace StackMHS.Betti.Tests

variable {K G : Type} [Field K] [Group G] (s : K →+* ℂ) (i : ℤ) {U : SchFT K}
  (a : G →* CategoryTheory.End U)

theorem pull_inverse (g : G) (x : (singularMHS s i U).W 0) :
    singularAction s i a g⁻¹ (singularAction s i a g x.val) = x.val := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
  rfl

variable [Nonempty (Compactification U)] [Finite G]

theorem compact_invariant_mem (n : ℤ) (x : (compactAction s i a).invariants) :
    x ∈ (compactInvariants s i a).W n ↔ x.val ∈ (compactSupport s i U).str.W n := Iff.rfl

#check @pull_inverse
#check @compact_invariant_mem
#print axioms pull_inverse
#print axioms compact_invariant_mem

end StackMHS.Betti.Tests
