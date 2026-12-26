/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 410–412, 414–417, 449–452, 431–433, 435–438.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Geometry.Log.DivisorSpec
public import StackMHS.Geometry.Log.ResidueSpec
public import StackMHS.Geometry.Log.OpenSpec
public import StackMHS.Geometry.QC.Comparison
public import StackMHS.Geometry.Log.EvalSpec
import StackMHS.Geometry.Log.DivisorProof
import StackMHS.Geometry.Log.ResidueProof
import StackMHS.Geometry.Log.OpenProof
import StackMHS.Geometry.QC.Projective
import StackMHS.Geometry.Log.EvalProof

/-!
# Geometric inputs to logarithmic comparison

The algebraic arguments supply the divisor and residue formulas and the
open-complement comparison. Coherent cohomology finiteness for projective
space and its consequences give the evaluation theorem.
-/

public theorem OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled :
    OAI.NumberTheory.Transcendence.LogSch.DivisorFacts :=
  @OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assemblyStep

public theorem OAI.NumberTheory.Transcendence.SnPair.ResidueFacts.assembled :
    OAI.NumberTheory.Transcendence.SnPair.ResidueFacts :=
  @OAI.NumberTheory.Transcendence.SnPair.assemblyStepResidue
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled)

public theorem OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.LogOpenComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled)

public theorem OAI.NumberTheory.Transcendence.QC.CohFinite.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.QC.CohFinite.{«u»} :=
  @OAI.NumberTheory.Transcendence.QC.CohFinite.assemblyStep.{«u»}

public theorem OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assembled :
    OAI.NumberTheory.Transcendence.LogFam.EvalFacts :=
  @OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assemblyStep
    (@OAI.NumberTheory.Transcendence.QC.CohFinite.assembled.{0})

public section

attribute [instance] OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled
  OAI.NumberTheory.Transcendence.SnPair.ResidueFacts.assembled
  OAI.NumberTheory.Transcendence.QC.CohFinite.assembled
  OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assembled
