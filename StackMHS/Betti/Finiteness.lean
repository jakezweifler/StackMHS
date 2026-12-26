/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 382–404.
Selected just the five proof applications for Betti finiteness. Import their
implementation modules locally and expose the two geometric conclusions.
-/
module

public import StackMHS.Betti.Lefschetz.HBFinite
public import StackMHS.Betti.Singular.AnRegular
import StackMHS.Geometry.Eff.QE
import StackMHS.Geometry.SA.TopologyStep
import StackMHS.Betti.Singular.AnRegularProof
import StackMHS.Betti.Lefschetz.HBFiniteProof

/-!
# Finiteness of Betti cohomology and flat base change

Use real quantifier elimination, semialgebraic triangulation and finite good
covers to prove the regularity input to the Mayer–Vietoris argument. We keep
the effective polynomial and triangulation APIs private to this assembly.
-/

theorem OAI.NumberTheory.Transcendence.Effective.EffQE.assembled :
    OAI.NumberTheory.Transcendence.Effective.EffQE :=
  @OAI.NumberTheory.Transcendence.Effective.EffQE.assemblyStep

theorem OAI.NumberTheory.Transcendence.Geo.SA.QE.assembled :
    OAI.NumberTheory.Transcendence.Geo.SA.QE :=
  @OAI.NumberTheory.Transcendence.Effective.DNF.assemblyStepQE
    (@OAI.NumberTheory.Transcendence.Effective.EffQE.assembled)

theorem OAI.NumberTheory.Transcendence.Geo.SATopology.assembled :
    OAI.NumberTheory.Transcendence.Geo.SATopology :=
  @OAI.NumberTheory.Transcendence.Geo.SATopology.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SA.QE.assembled)

public theorem OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled :
    OAI.NumberTheory.Transcendence.Betti.AnRegular :=
  @OAI.NumberTheory.Transcendence.Betti.AnRegular.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SATopology.assembled)

public theorem OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled :
    OAI.NumberTheory.Transcendence.Cell.HBFinite :=
  @OAI.NumberTheory.Transcendence.Cell.HBFinite.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)

public section

attribute [instance] OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled
  OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled

namespace StackMHS.Betti

open AlgebraicGeometry OAI.NumberTheory.Transcendence

variable {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ)

/-- The rational cohomology of a finite formal complex of SFT schemes is finite. -/
theorem finite_HB : Module.Finite ℚ (X.HB s ℚ i) := inferInstance

/-- Extension of coefficients from ℚ to ℂ computes complex Betti cohomology. -/
theorem isBaseChange_HB : IsBaseChange ℂ (X.castB s i ℚ ℂ) :=
  X.isBaseChange_castB s i ℚ ℂ

end StackMHS.Betti
