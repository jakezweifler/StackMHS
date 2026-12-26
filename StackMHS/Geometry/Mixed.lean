/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 881–885, 887–891.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Geometry.Comparison
public import StackMHS.Hodge.Deligne.Mixed
import StackMHS.Hodge.Deligne.MixedAssembly

/-!
# Geometric comparison and opposition

Complete the comparison for finite diagrams of separated finite-type
schemes and apply logarithmic purity to obtain opposition. These two
proofs close the dependency chain recorded in docs/OpenAI.md.
-/

public theorem OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.HodgeComparison :=
  @OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled)

public theorem OAI.NumberTheory.Transcendence.Geo.Mixed.assembled :
    OAI.NumberTheory.Transcendence.Geo.Mixed :=
  @OAI.NumberTheory.Transcendence.Geo.Mixed.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled)

public section

attribute [instance] OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assembled
  OAI.NumberTheory.Transcendence.Geo.Mixed.assembled
