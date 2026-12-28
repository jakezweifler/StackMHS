/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 850–853.
Extract the proof step for the Betti Künneth theorem on cells.
-/
module

public import StackMHS.Duality.Assembly
public import StackMHS.Betti.Finiteness
public import StackMHS.Geometry.PD.GraphClass
import StackMHS.Betti.Singular.KunBProof

/-! # Betti Künneth isomorphisms for finite diagrams of schemes -/

public theorem OAI.NumberTheory.Transcendence.Cell.KunB.assembled :
    OAI.NumberTheory.Transcendence.Cell.KunB :=
  @OAI.NumberTheory.Transcendence.Cell.KunB.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)

public section

attribute [instance] OAI.NumberTheory.Transcendence.Cell.KunB.assembled
