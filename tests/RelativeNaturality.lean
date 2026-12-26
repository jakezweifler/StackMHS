module

import StackMHS.Boundary.RelativeNaturality

open CategoryTheory AlgebraicGeometry Opposite
open StackMHS StackMHS.Betti StackMHS.ActionNerve

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {U : SchFT K}
    [Nonempty (Compactification U)] (a : G →* End U) (φ : H →* G)

/-- Restriction of the group action preserves the compact-support class. -/
theorem restrict_support (x : compactlySupported s i a) :
    (MHSCat.hom (compactlySupportedIso s i (a.comp φ)).hom
      (MHSCat.hom (supportPull s i (a.comp φ) a φ (𝟙 U) (fun _ => by simp)) x)).val =
    (MHSCat.hom (compactlySupportedIso s i a).hom x).val := by
  have h := congrArg (fun f : compactlySupported s i a ⟶ MHSCat.of (compactInvariants s i (a.comp φ)) =>
    (MHSCat.hom f x).val)
    (supportPull_invariants s i (a.comp φ) a φ (𝟙 U) (fun _ => by simp))
  refine h.trans ?_
  change MHSCat.hom (properPull s i (𝟙 U)) (MHSCat.hom (compactlySupportedIso s i a).hom x).val = _
  rw [properPull_id]
  rfl

#print axioms ActionNerve.map_square
#print axioms Compactification.Action.nervePairMap
#print axioms Compactification.Action.supportOrbit_map
#print axioms Compactification.Action.totalSupportIso_naturality
#print axioms Compactification.Action.nerveSupportIso_naturality
#print axioms Compactification.Action.compare_hom
#print axioms supportPull_invariants
#print axioms supportPull_id
#print axioms supportPull_comp
#print axioms supportPull_model
#print axioms supportPull_realized
#print axioms restrict_support
