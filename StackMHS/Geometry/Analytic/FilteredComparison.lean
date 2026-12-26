/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Analytic/FilteredComparison.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Analytic.FilComparison

/-!
# Node: comparison of holomorphic and smooth forms
-/

public section

namespace OAI.NumberTheory.Transcendence.Analytic

open Form

/-- On complex manifolds, inclusion of holomorphic into smooth forms is
a filtered quasi-isomorphism. -/
class FilteredComparison : Prop where
  full (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] :
    (shOfHol X).cxHom.Qiso
  fil (X : Type) [TopologicalSpace X] [Plots X] [CManifold X] (p : ℤ) :
    (shOfHolFil X p).Qiso

end OAI.NumberTheory.Transcendence.Analytic
