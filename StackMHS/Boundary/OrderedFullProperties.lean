module

public import StackMHS.Boundary.NormalCrossings
public import StackMHS.Geometry.NCStrata

/-!
# Branch maps on a normal crossings atlas

The normalization of the divisor maps finitely and unramifiedly to
the ambient scheme. The same properties hold on the overlap by
Cartesian base change.
-/

public section

open AlgebraicGeometry CategoryTheory Stacks.Divisors

universe u

namespace StackMHS.Boundary.NCAtlas

variable {S : Scheme.{u}} (A : NCAtlas S)

scoped instance finite_branchMap : IsFinite A.branchMap := by
  have := (NCStrata.normalization A.divisor A.normalCrossings).1
  exact inferInstanceAs (IsFinite (divisorNormalization A.divisor ≫ A.divisor.subschemeι))

scoped instance unramified_branchMap : Unramified A.branchMap := by
  have := (NCStrata.normalization A.divisor A.normalCrossings).2.1
  exact unramified_divisorNormalizationToAmbient A.divisor

scoped instance finite_overlapMap : IsFinite A.overlapMap :=
  MorphismProperty.of_isPullback A.sourceSquare.flip A.finite_branchMap

scoped instance unramified_overlapMap : Unramified A.overlapMap :=
  MorphismProperty.of_isPullback A.sourceSquare.flip A.unramified_branchMap

end StackMHS.Boundary.NCAtlas
