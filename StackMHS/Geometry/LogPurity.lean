/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 423–429.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Geometry.LogInputs
public import StackMHS.Geometry.AnalyticInputs
public import StackMHS.Geometry.Kahler.LogPurity
import StackMHS.Geometry.Kahler.LogPurityProof

/-!
# Purity of the logarithmic comparison

Apply the Kähler argument to the filtered holomorphic comparison, divisor
and residue formulas, and cohomology of the punctured polydisc.
-/

public theorem OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled :
    OAI.NumberTheory.Transcendence.Analytic.LogPurity :=
  @OAI.NumberTheory.Transcendence.Analytic.LogPurity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assembled)
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled)
    (@OAI.NumberTheory.Transcendence.SnPair.ResidueFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.assembled)

public section

attribute [instance] OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled
