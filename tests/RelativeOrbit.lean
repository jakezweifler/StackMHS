module

import StackMHS.Boundary.RelativeOrbit

open CategoryTheory AlgebraicGeometry Opposite OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti StackMHS.ActionNerve

variable {G : Type} [Group G] [Finite G] {K : Type} [Field K]
  (s : K →+* ℂ) (i : ℤ) {U : SchFT K} (a : G →* End U)
  (A : Compactification U)

/-- In particular, every proper model, with no preassigned action, can
be replaced by one giving the invariant compact supports. -/
theorem exists_relative_model : ∃ (T : Compactification U) (_ : T ⟶ A)
    (r : T.Action a), letI : Nonempty (Compactification U) := ⟨A⟩
    Nonempty (r.nerveSupports s i ≅ MHSCat.of (compactInvariants s i a)) := by
  let : Nonempty (Compactification U) := ⟨A⟩
  exact ⟨A.refinement a, A.refinementHom a, A.refinementAction a,
    ⟨(A.refinementAction a).nerveSupportIso s i⟩⟩

open Compactification

#print axioms Extension.toCommon
#print axioms Compactification.finite_refinement
#print axioms Compactification.exists_equivariant
#print axioms Compactification.exists_equivariant_extension
#print axioms Compactification.Action.pair
#print axioms Compactification.Action.boundary_unique
#print axioms Compactification.Action.ambient_comm
#print axioms Compactification.Action.boundaryMap_comm
#print axioms properPull_equivariant
#print axioms invariantProperPull
#print axioms invariantProperPull_id
#print axioms invariantProperPull_comp
#print axioms Compactification.Action.support_equivariant
#print axioms OrbitMap.modelIso
#print axioms relative_descends
#print axioms relativeTotalIso_equivariant
#print axioms relativeQuotientIso
#print axioms relativeQuotientIso_hom
#print axioms Compactification.Action.nerveSupportIso
#print axioms Compactification.Action.nerveSupportIso_hom
#print axioms Compactification.Action.compare_refl
#print axioms Compactification.Action.compare_trans
#print axioms compactlySupportedIso
#print axioms compactificationIso
#print axioms exists_relative_model
