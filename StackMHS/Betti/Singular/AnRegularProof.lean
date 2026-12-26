/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/AnRegularProof.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Scope the concrete-instance lint to this conditional assembly module.
-/
module

public import StackMHS.Betti.Singular.AnRegular
public import StackMHS.Geometry.SA.Topology
import StackMHS.Geometry.SA.Scheme

/-! # Betti regularity via semialgebraic topology -/

public section

set_option linter.concreteInstances false

namespace OAI.NumberTheory.Transcendence.Betti

open Geo

theorem AnRegular.assemblyStep [SATopology] : AnRegular where
  regular X s := SASpace.bettiRegular Set.univ (X.pt s)
  finite X s := SASpace.mvFinite Set.univ (X.pt s)

end OAI.NumberTheory.Transcendence.Betti
