/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Eff/MoreData.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Eff.Data

/-! A convenient combined task for a finite type. -/

namespace OAI.NumberTheory.Transcendence.Effective

@[expose] public noncomputable def finData (α : Type*) [ERep α] : ETask := decEqE α ∧ₑ listAll α

end OAI.NumberTheory.Transcendence.Effective
