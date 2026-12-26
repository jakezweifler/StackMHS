module

import StackMHS.Geometry.Mixed
import all StackMHS.Betti.Finiteness

open OAI.NumberTheory.Transcendence

-- Check proposition types separately from dependencies of the proof terms.
#check @Analytic.FilteredComparison.assembled
#print axioms Analytic.FilteredComparison.assembled
#check @Analytic.LogPurity.assembled
#print axioms Analytic.LogPurity.assembled
#check @Analytic.Punctured.Calculation.assembled
#print axioms Analytic.Punctured.Calculation.assembled
#check @Analytic.RungeVanishing.assembled
#print axioms Analytic.RungeVanishing.assembled
#check @Betti.AnRegular.assembled
#print axioms Betti.AnRegular.assembled
#check @BettiExcision.assembled
#print axioms BettiExcision.assembled
#check @Cell.HBFinite.assembled
#print axioms Cell.HBFinite.assembled
#check @Deligne.RatioBlowup.assembled
#print axioms Deligne.RatioBlowup.assembled
#check @Deligne.ValDensity.assembled
#print axioms Deligne.ValDensity.assembled
#check @Effective.EffQE.assembled
#print axioms Effective.EffQE.assembled
#check @Geo.AnalyticFiltered.assembled
#print axioms Geo.AnalyticFiltered.assembled
#check @Geo.Comparison.assembled
#print axioms Geo.Comparison.assembled
#check @Geo.DRComparison.assembled
#print axioms Geo.DRComparison.assembled
#check @Geo.LogComparison.assembled
#print axioms Geo.LogComparison.assembled
#check @Geo.LogOpenComparison.assembled
#print axioms Geo.LogOpenComparison.assembled
#check @Geo.SA.QE.assembled
#print axioms Geo.SA.QE.assembled
#check @Geo.SATopology.assembled
#print axioms Geo.SATopology.assembled
#check @LogFam.EvalFacts.assembled
#print axioms LogFam.EvalFacts.assembled
#check @LogSch.DivisorFacts.assembled
#print axioms LogSch.DivisorFacts.assembled
#check @QC.CohFinite.assembled
#print axioms QC.CohFinite.assembled
#check @QC.GAGA.assembled
#print axioms QC.GAGA.assembled
#check @Resolution.assembled
#print axioms Resolution.assembled
#check @SnPair.ProjectiveInputs.assembled
#print axioms SnPair.ProjectiveInputs.assembled
#check @SnPair.ResidueFacts.assembled
#print axioms SnPair.ResidueFacts.assembled
#check @TopSite.LocalSlice.assembled
#print axioms TopSite.LocalSlice.assembled
#check @ZigComparison.assembled
#print axioms ZigComparison.assembled
#check @Geo.HodgeComparison.assembled
#print axioms Geo.HodgeComparison.assembled
#check @Geo.Mixed.assembled
#print axioms Geo.Mixed.assembled
#synth Geo.Mixed
