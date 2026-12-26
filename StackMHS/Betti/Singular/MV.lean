/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/MV.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Scope the concrete-instance linter to allow conditional proof steps.
-/
module

public import StackMHS.Betti.Singular.Excision
public import StackMHS.Betti.Singular.Scalar
public import StackMHS.Hodge.Deligne.MV
public import StackMHS.Betti.Lefschetz.An

/-! Betti presheaf satisfies MV. -/

-- Conditional interfaces receive their instances in separate assembly proofs.
set_option linter.concreteInstances false

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

lemma mv_an [BettiExcision] {S : Scheme.{0}} (s : S.pt ℂ) (A : Type) [AddCommGroup A] :
    Deligne.MV (via (SFT.anFunctor s) A) where
  empty {X} h i := by
    have : IsEmpty (X.pt s) := ⟨fun x => h.false (x.val.hom default)⟩
    change Subsingleton ((cochain A (X.pt s)).H i)
    infer_instance
  square {X Y Z W i f g j} e h := BettiExcision.excision s A i f g j e.isExcision h

end OAI.NumberTheory.Transcendence.Betti
