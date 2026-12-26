module

import StackMHS.Hodge.ActionInvariants

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti StackMHS.ActionNerve StackMHS.Descent.SimplicialBetti

#check @FiniteDescent.stable_descends
#check @ActionNerve.quotientIso
#check @ActionNerve.pull_range
#print axioms OrbitMap.five
#print axioms FiniteDescent.stage_descends
#print axioms FiniteDescent.stable_descends
#print axioms SFTSum.cohomologyEquiv
#print axioms ActionNerve.nerve
#print axioms ActionNerve.deckAction
#print axioms ActionNerve.quotient
#print axioms ActionNerve.normalize_deck
#print axioms ActionNerve.extra
#print axioms ActionNerve.degree_descends
#print axioms ActionNerve.descends
#print axioms ActionNerve.totalIso_equivariant
#print axioms ActionNerve.pull_injective
#print axioms ActionNerve.pull_range
#print axioms ActionNerve.bijective
#print axioms ActionNerve.quotientIso

/-- A trivial action of a finite group has no effect on rational cohomology. -/
example {K G : Type} [Field K] [Group G] [Finite G] (s : K →+* ℂ) (i : ℤ)
    (X : SchFT K) : Function.Bijective (ActionNerve.pull s i (1 : G →* End X)).toLinearMap := by
  refine ⟨ActionNerve.pull_injective _ _ _, fun x => ?_⟩
  apply LinearMap.mem_range.mp
  rw [ActionNerve.pull_range, singularAction_mem]
  intro g
  change singularPull s i (𝟙 X) x = x
  rw [singularPull_id]
  rfl

/-- No comparison or freeness assumptions occur on the input action. -/
example {G : Type} [Group G] [Finite G] {X : SchFT ℂ} (a : G →* End X) (i n : ℤ) :
    ((simplicialMHS (RingHom.id ℂ) i (nerve a)).W n).map
        (ActionNerve.pull (RingHom.id ℂ) i a).toLinearMap =
      (singularAction (RingHom.id ℂ) i a).invariants ⊓ (schemeMHS (RingHom.id ℂ) i X).W n := by
  rw [MHS.Hom.strictW, ActionNerve.pull_range]
