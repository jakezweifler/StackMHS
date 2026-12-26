/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Deligne/GeometryAssembly.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Hodge.Deligne.Detect
public import StackMHS.Hodge.Deligne.Density
import StackMHS.Hodge.Deligne.Ratio
import StackMHS.Geometry.Blowup.Proper
import StackMHS.Geometry.Smooth.Reduced
import StackMHS.Geometry.Proj.Projective

/-! # Geometric inputs to valuation lemmas -/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

theorem Deligne.RatioBlowup.assemblyStep : Deligne.RatioBlowup :=
  Deligne.RatioBlowup.of_proper (fun _ _ h hp => hp.proper h)

theorem SnPair.ProjectiveInputs.assemblyStep : SnPair.ProjectiveInputs where
  smooth X := Smooth.isReduced X.π
  prod X Y := by
    intro _ _
    rw [← (SFT.fst X Y).over]
    have : IsProjective (SFT.fst X Y).hom :=
      CategoryTheory.MorphismProperty.of_isPullback (SFT.prod_pb X Y).flip inferInstance
    infer_instance
  affine X := IsQuasiProjective.of_affine X.π

end OAI.NumberTheory.Transcendence
