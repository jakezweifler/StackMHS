/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Scheme/StalkInstances.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Betti.Scheme.Stalk
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.FunctionField

/-! # Stalk instances -/

public section

namespace AlgebraicGeometry.Scheme

universe u
variable {X : Scheme.{u}}

instance (x : X) [IsLocallyNoetherian X] : IsNoetherianRing (X.Os x) :=
  inferInstanceAs (IsNoetherianRing (X.presheaf.stalk x))

instance (x : X) [IsReduced X] : _root_.IsReduced (X.Os x) :=
  inferInstanceAs (_root_.IsReduced (X.presheaf.stalk x))

instance (x : X) [IsIntegral X] : IsDomain (X.Os x) :=
  inferInstanceAs (IsDomain (X.presheaf.stalk x))

end AlgebraicGeometry.Scheme
