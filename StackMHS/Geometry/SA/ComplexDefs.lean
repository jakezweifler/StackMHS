/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/SA/ComplexDefs.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.SA.Defs
public import Mathlib.Basic.Complex.Basic

/-! The two coordinates of complex numbers. -/

namespace OAI.NumberTheory.Transcendence.Geo

public instance : SACoord ℂ :=
  ⟨fun f => f = Complex.re ∨ f = Complex.im⟩

end OAI.NumberTheory.Transcendence.Geo
