/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 406–408, 419–421.
Extract only the listed proof steps and expose their conclusions in StackMHS.
-/
module

public import StackMHS.Geometry.Analytic.FilteredComparison
public import StackMHS.Geometry.Kahler.Punctured
import StackMHS.Geometry.Analytic.Dolbeault
import StackMHS.Geometry.Analytic.PuncturedProof

/-!
# The analytic inputs for logarithmic purity

Use filtered Dolbeault comparison and the calculation of the cohomology of
a punctured polydisc via the invariant forms on its torus retract.
-/

public theorem OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assembled :
    OAI.NumberTheory.Transcendence.Analytic.FilteredComparison :=
  @OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assemblyStep

public theorem OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.assembled :
    OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation :=
  @OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.assemblyStep

public section

attribute [instance] OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assembled
