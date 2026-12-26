/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/AnRegular.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Scope the concrete-instance lint to this conditional regularity interface.
-/
module

public import StackMHS.Betti.Singular.Spaces
public import StackMHS.Betti.An.Arrow

/-! # Regularity input for Betti cohomology of schemes -/

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Betti

class AnRegular : Prop where
  regular {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) : BettiRegular (X.pt s)
  finite {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) : MVFinite (X.pt s)

end OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

open OAI.NumberTheory.Transcendence.Betti

-- The instance is supplied separately by the assembly of AnRegularProof.
set_option linter.concreteInstances false

variable [AnRegular] {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)

lemma bettiRegular : BettiRegular (X.pt s) := AnRegular.regular X s

lemma mvFinite : MVFinite (X.pt s) := AnRegular.finite X s

end AlgebraicGeometry.SFT
