module

import StackMHS.Hodge.ActionNatural

open CategoryTheory AlgebraicGeometry Opposite OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti StackMHS.ActionNerve StackMHS.Descent.SimplicialBetti

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {X : SchFT K}
    (a : G →* End X) (φ : H →* G)

/-- Restricting the action along φ leaves the singular class unchanged. -/
theorem restrict_action (x : HB (Sp.pt s) ℚ (nerve a) i) :
    pull s i (a.comp φ) (simplicialPull s i
      (ActionNerve.map (a.comp φ) a φ (𝟙 X) (fun _ => by simp)) x) = pull s i a x := by
  rw [pull_naturality, singularPull_id]
  rfl

#print axioms ActionNerve.homogeneousOfHom
#print axioms ActionNerve.augmentedMap
#print axioms ActionNerve.map
#print axioms ActionNerve.map_id
#print axioms ActionNerve.map_comp
#print axioms ActionNerve.deck_homogeneousOfHom
#print axioms ActionNerve.quotient_map
#print axioms ActionNerve.totalIso_naturality
#print axioms ActionNerve.pull_naturality
#print axioms ActionNerve.invariantPull
#print axioms ActionNerve.quotientIso_naturality
#print axioms restrict_action
