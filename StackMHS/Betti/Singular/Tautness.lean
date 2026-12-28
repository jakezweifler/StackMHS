/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/Tautness.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Betti.Singular.SubH
public import StackMHS.Betti.Singular.Spaces

/-!
# Tautness

Assembly spec on extension of cohomology classes to neighborhoods.
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Betti

variable {X : Type} [TopologicalSpace X] {s t : Set X}

@[simps!] def subIncl (h : s ⊆ t) : C(s, t) :=
  ⟨inclusion h, continuous_inclusion h⟩

lemma subVal_subIncl (h : s ⊆ t) : (subVal t).comp (subIncl h) = subVal s := rfl

class Tautness : Prop where
  extend {R X : Type} [Ring R] [TopologicalSpace X] {s : Set X}
    (reg : BettiRegular X) (reg' : BettiRegular s) {i : ℤ} (x : cohom R s i) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : s ⊆ U, ∃ y, pullH R (subIncl h) i y = x
  lift {R X : Type} [Ring R] [TopologicalSpace X] {s : Set X}
    (reg : BettiRegular X) (reg' : BettiRegular s) {i : ℤ} (x : subH R s i) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : s ⊆ U, ∃ y, subForget R h i y = x

end OAI.NumberTheory.Transcendence.Betti
