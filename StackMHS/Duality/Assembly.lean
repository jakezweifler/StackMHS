/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 830–848.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Betti.Singular.PD
public import StackMHS.Geometry.PD.CompactPair
import StackMHS.Betti.Singular.ZonePD
import StackMHS.Betti.Singular.ZonePurity
import StackMHS.Betti.Singular.ZoneSupport
import StackMHS.Betti.Singular.ZoneTrace

/-! # Assemble topological Poincaré duality for compact pairs -/

public theorem OAI.NumberTheory.Transcendence.Betti.Purity.assembled :
    OAI.NumberTheory.Transcendence.Betti.Purity :=
  @OAI.NumberTheory.Transcendence.Betti.Purity.assemblyStep

public theorem OAI.NumberTheory.Transcendence.Betti.TracePurity.assembled :
    OAI.NumberTheory.Transcendence.Betti.TracePurity :=
  @OAI.NumberTheory.Transcendence.Betti.TracePurity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.Purity.assembled)

public theorem OAI.NumberTheory.Transcendence.Betti.SupportProducts.assembled :
    OAI.NumberTheory.Transcendence.Betti.SupportProducts :=
  @OAI.NumberTheory.Transcendence.Betti.SupportProducts.assemblyStep

public theorem OAI.NumberTheory.Transcendence.Betti.Poincare.assembled :
    OAI.NumberTheory.Transcendence.Betti.Poincare :=
  @OAI.NumberTheory.Transcendence.Betti.Poincare.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.TracePurity.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.Purity.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.SupportProducts.assembled)

public section

attribute [instance] OAI.NumberTheory.Transcendence.Betti.Poincare.assembled
