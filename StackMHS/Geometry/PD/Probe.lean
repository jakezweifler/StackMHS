/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/PD/Probe.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Deep.ProjectiveLine.Line
public import StackMHS.Geometry.Proj.Relative
public import StackMHS.Betti.Point.Power
public import StackMHS.Geometry.PD.Defs

/-! # The test model for a smooth pair

For Thom classes in codimension `a` we will test with the pair of
the origin in the product of `a` projective lines.
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace AlgebraicGeometry.SFT

variable (S : Scheme.{0}) (a : ℕ)

/-- The projective line as an object of SFT. -/
abbrev pline := PSpace.rel (Fin 2) S

def plineZero : base S ⟶ pline S :=
  ⟨ProjectiveLine.zero S, ProjectiveLine.center_π S 0⟩

/-- The product of projective lines. -/
abbrev probe := (pline S).power a

def probeZero : base S ⟶ probe S a :=
  powerLift fun _ => plineZero S

end AlgebraicGeometry.SFT
