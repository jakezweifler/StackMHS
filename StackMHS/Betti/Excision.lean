/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 466–468, 470–474.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Betti.Finiteness
public import StackMHS.Betti.Singular.Excision
public import StackMHS.Geometry.TopSite.LocalSlice
import StackMHS.Geometry.QC.DirectImage
import StackMHS.Geometry.Deep.Artin.BettiProof

/-!
# Excision for the Betti complex of a scheme

Assemble the local-slice theorem and regularity of the complex points.
The excision statements concern a pullback square or a proper modification
that is an isomorphism outside the closed locus.
-/

public theorem OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{«a», «b»} :
    OAI.NumberTheory.Transcendence.TopSite.LocalSlice.{«a», «b»} :=
  @OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assemblyStep.{«a», «b»}

public theorem OAI.NumberTheory.Transcendence.BettiExcision.assembled :
    OAI.NumberTheory.Transcendence.BettiExcision :=
  @OAI.NumberTheory.Transcendence.BettiExcision.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{0, 0})

public section

attribute [instance] OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled
  OAI.NumberTheory.Transcendence.BettiExcision.assembled
