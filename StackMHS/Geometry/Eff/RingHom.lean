/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Eff/RingHom.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Eff.QuotDefs
public import StackMHS.Geometry.Eff.Tactic

/-! # Basic RingHom eff rules

We provide the **elimination direction** as an automation rule:
evaluation given the bundled hom. To compute a bundled hom, use
`eff_intro` or `eff_rep`. We don't also do this automatically as
it can cause loops.

Accordingly, for operations returning a RingHom you may want to
provide `[effect]` lemmas with the **bundled** hom in the conclusion,
rather than just its evaluation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

@[effect low] lemma ringHom_coe :
    Can (ALL (R : Type u) [NonAssocSemiring R] [ERep R]
          (S : Type v) [NonAssocSemiring S] [ERep S],
      INPUT f : R →+* S, getE (⇑f)) := by
  eff_intro _ _ _ _ _ _ (f, h)
  eff_apply h

@[effect] lemma ringHom_id :
    Can (ALL (R : Type u) [NonAssocSemiring R] [ERep R], getE (RingHom.id R)) := by
  eff_intro _ _ _ (x, h)
  eff_apply h

@[effect] lemma ringHom_comp :
    Can (ALL (R : Type u) [NonAssocSemiring R] [ERep R]
          (S : Type v) [NonAssocSemiring S] [ERep S]
          (T : Type w) [NonAssocSemiring T] [ERep T],
      INPUT (f : R →+* S) (g : S →+* T), getE (g.comp f)) := by
  eff_intro _ _ _ _ _ _ _ _ _ f g x
  eff_change getE (g (f x))
  eff

end OAI.NumberTheory.Transcendence.Effective
