/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 462–464, 476–478, 480–482, 484–488.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Geometry.Resolution.Spec
public import StackMHS.Hodge.Deligne.Density
public import StackMHS.Hodge.Deligne.Detect
import StackMHS.Geometry.Resolution.Main
import StackMHS.Hodge.Deligne.GeometryAssembly

/-!
# Resolution and geometric comparison inputs in characteristic zero

Combine resolution with the geometric facts about the smooth basis to
obtain the valuation-point refinement theorem. This is the scheme case.
-/

public theorem OAI.NumberTheory.Transcendence.Resolution.assembled :
    OAI.NumberTheory.Transcendence.Resolution :=
  @OAI.NumberTheory.Transcendence.Resolution.assemblyStep

public theorem OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assembled :
    OAI.NumberTheory.Transcendence.Deligne.RatioBlowup :=
  @OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assemblyStep

public theorem OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assembled :
    OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs :=
  @OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assemblyStep

public theorem OAI.NumberTheory.Transcendence.Deligne.ValDensity.assembled :
    OAI.NumberTheory.Transcendence.Deligne.ValDensity :=
  @OAI.NumberTheory.Transcendence.Deligne.ValDensity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Resolution.assembled)
    (@OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assembled)

public section

attribute [instance] OAI.NumberTheory.Transcendence.Resolution.assembled
  OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assembled
  OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assembled
  OAI.NumberTheory.Transcendence.Deligne.ValDensity.assembled
open AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace StackMHS.Geometry

variable {K : Type} [Field K] [CharZero K]

/-- Smooth quasi-projective schemes admit dense SNC compactifications. -/
theorem denseCompactification (X : SchFT K) [Smooth X.π] [IsQuasiProjective X.π] :
    ∃ B : SNC K, B.U = X ∧ IsDominant B.j.hom :=
  SnPair.compactify X

/-- A smooth affine scheme can be compactified with hyperplane boundary. -/
theorem affineCompactification (X : SchFT K) [Smooth X.π] [IsAffine X.X] :
    ∃ M : Resolution.Model X.π, IsProjective M.π ∧ M.Hyperplane :=
  Resolution.compactifyAffine X.π inferInstance

end StackMHS.Geometry
