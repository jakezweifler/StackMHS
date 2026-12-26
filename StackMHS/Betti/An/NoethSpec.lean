/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/An/NoethSpec.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Betti.An.HolOs
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Noetherianity on polydiscs — assembly interface
-/

public section

namespace OAI.NumberTheory.Transcendence.Analytic

class NoethGerms : Prop where
  isNoetherianRing {ι : Type} [Finite ι] (x : ι → ℂ) : IsNoetherianRing (HolOs x)
  maximalIdeal_eq {ι : Type} [Finite ι] (x : ι → ℂ) :
    IsLocalRing.maximalIdeal (HolOs x) =
      Ideal.span (Set.range fun i => holGerm x fun y => y i - x i)

end OAI.NumberTheory.Transcendence.Analytic
