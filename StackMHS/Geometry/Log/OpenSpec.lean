/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Log/OpenSpec.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Log.Compact

/-! # Comparison from algebraic log to algebraic ordinary -/

namespace OAI.NumberTheory.Transcendence.Geo

@[expose] public def LogOpenComparison : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], (LogOpen K).Qiso

end OAI.NumberTheory.Transcendence.Geo
