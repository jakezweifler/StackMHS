/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 440–442, 444–447, 454–460.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Geometry.LogInputs
public import StackMHS.Geometry.Analytic.RungeExhaustion
public import StackMHS.Geometry.QC.GAGA
public import StackMHS.Geometry.Log.ComparisonSpec
import StackMHS.Geometry.Analytic.RungeVanishing
import StackMHS.Geometry.QC.GAGAProof
import StackMHS.Geometry.Log.ComparisonProof

/-!
# Algebraic and analytic logarithmic comparison

The Runge vanishing theorem supplies the analytic input to GAGA. Combine
this with the geometric residue, evaluation and open-complement results.
-/

public theorem OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assembled :
    OAI.NumberTheory.Transcendence.Analytic.RungeVanishing :=
  @OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assemblyStep

public theorem OAI.NumberTheory.Transcendence.QC.GAGA.assembled :
    OAI.NumberTheory.Transcendence.QC.GAGA :=
  @OAI.NumberTheory.Transcendence.QC.GAGA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assembled)

public theorem OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.LogComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled)
    (@OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assembled)
    (@OAI.NumberTheory.Transcendence.QC.GAGA.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assembled)

public section

attribute [instance] OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assembled
  OAI.NumberTheory.Transcendence.QC.GAGA.assembled
  OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled
