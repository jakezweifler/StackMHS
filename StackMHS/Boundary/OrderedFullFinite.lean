module

public import StackMHS.Boundary.OrderedFullChains
import StacksFrontier.Topology.Noetherian.LocallyConnected

/-!
# Finiteness of the symmetric boundary complex in each degree

A quasi-compact locally Noetherian chart has Noetherian full powers
because the branch morphism is finite. Finiteness of components passes to
the chart coequalizer and then to the subcomplex of distinct tuples.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace StackMHS.Boundary

theorem Ordered.finite_fullPower {B X : Scheme.{u}} [IsLocallyNoetherian X] [CompactSpace X]
    (ν : B ⟶ X) [IsFinite ν] (n : ℕ) : Finite ((fullPower ν).Cell n) := by
  have := NCStrata.finite_fibrePowerProj ν n
  have : CompactSpace (fibrePower ν n) :=
    QuasiCompact.compactSpace_of_compactSpace (fibrePowerProj ν n)
  have : AlgebraicGeometry.IsNoetherian (fibrePower ν n) :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian (fibrePowerProj ν n) }
  exact TopologicalSpace.NoetherianSpace.finite_connectedComponents (fibrePower ν n)

namespace NCAtlas

variable {S : Scheme.{u}} (A : NCAtlas S) [CompactSpace A.groupoid.objects.left]

scoped instance finite_fullBoundary (n : ℕ) : Finite (A.fullBoundary.Cell n) :=
  have := Ordered.finite_fullPower A.branchMap n
  Finite.of_surjective _ (A.fullProjection_surjective n)

scoped instance finite_boundary (n : ℕ) : Finite (A.boundary.Cell n) :=
  Finite.of_injective _ (A.boundaryInclusion_injective n)

theorem finite_boundary_chains (n : ℕ) : FiniteDimensional ℚ (A.boundary.chains.X n) :=
  A.boundary.finiteDimensional_chains

theorem finite_boundary_cochains (n : ℕ) : FiniteDimensional ℚ (A.boundary.cochains.X n) :=
  inferInstanceAs (FiniteDimensional ℚ (A.boundary.alternating n))

theorem finite_boundary_homology (n : ℕ) : FiniteDimensional ℚ (A.boundary.chains.homology n) :=
  have := A.finite_boundary_chains n
  finiteDimensional_homology _ _

theorem finite_boundary_cohomology (n : ℕ) :
    FiniteDimensional ℚ (A.boundary.cochains.homology n) :=
  have := A.finite_boundary_cochains n
  finiteDimensional_homology _ _

end NCAtlas
end StackMHS.Boundary
