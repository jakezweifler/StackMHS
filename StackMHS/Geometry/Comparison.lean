/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 490–500, 507–512, 872–879.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Geometry.Compactification
public import StackMHS.Betti.SheafComparison
public import StackMHS.Betti.Excision
public import StackMHS.Geometry.LogComparison
public import StackMHS.Geometry.LogPurity
public import StackMHS.Hodge.Deligne.HodgeOps
import StackMHS.Hodge.Deligne.BuildComparison

/-!
# Filtered analytic comparison

Assemble de Rham comparison from resolution, logarithmic comparison,
purity and Betti excision. The singular and sheaf comparison and Betti
finiteness then supply the geometric comparison for filtered complexes.
-/

public theorem OAI.NumberTheory.Transcendence.Geo.DRComparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.DRComparison :=
  @OAI.NumberTheory.Transcendence.Geo.DRComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Resolution.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.BettiExcision.assembled)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{0, 0})
    (@OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assembled)
    (@OAI.NumberTheory.Transcendence.Deligne.ValDensity.assembled)

public theorem OAI.NumberTheory.Transcendence.Geo.Comparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.Comparison :=
  @OAI.NumberTheory.Transcendence.Geo.Comparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.DRComparison.assembled)
    (@OAI.NumberTheory.Transcendence.ZigComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled)

public theorem OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assembled :
    OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered :=
  @OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)
    (@OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assembled)
    (@OAI.NumberTheory.Transcendence.Deligne.ValDensity.assembled)

public section

attribute [instance] OAI.NumberTheory.Transcendence.Geo.DRComparison.assembled
  OAI.NumberTheory.Transcendence.Geo.Comparison.assembled
  OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assembled
