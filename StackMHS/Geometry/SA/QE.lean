/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/SA/QE.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.SA.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Quantifier-free formulas and the QE node -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Geo.SA

/-- Finite Boolean combination of polynomial sign conditions over the
coefficient ring. This is the direct definition of semialgebraic. -/
inductive QF {R : Type*} [CommRing R] (e : R →+* ℝ)
    {ι : Type*} : ((ι → ℝ) → Prop) → Prop where
  | pos (f : MvPolynomial ι R) : QF e (fun x => 0 < f.eval₂ e x)
  | and {p q} : QF e p → QF e q → QF e (fun x => p x ∧ q x)
  | not {p} : QF e p → QF e (fun x => ¬p x)

/-- Node for real quantifier elimination. -/
class QE : Prop where
  elim {n : ℕ} {k : Set ℝ} {p : (Fin n → ℝ) → Prop} :
    Raw k p → QF (Subring.closure k).subtype p

end OAI.NumberTheory.Transcendence.Geo.SA
