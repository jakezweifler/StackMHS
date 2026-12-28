module

import StackMHS.Geometry.NCStrata

open CategoryTheory AlgebraicGeometry Stacks.Divisors StackMHS.NCStrata

#check StackMHS.NCStrata.normalization
#check StackMHS.NCStrata.distinct
#check StackMHS.NCStrata.smooth

#print axioms StackMHS.NCStrata.finite_fibrePowerProj
#print axioms StackMHS.NCStrata.normalization
#print axioms StackMHS.NCStrata.distinct_closed
#print axioms StackMHS.NCStrata.distinct
#print axioms StackMHS.NCStrata.regular
#print axioms StackMHS.NCStrata.smooth

-- Double points, including pairs of different branches of the same component.
example {K : Type} [Field K] [CharZero K] (X : SchFT K) [IsProper X.π]
    (D : X.X.IdealSheafData) (hD : IsNormalCrossingsDivisor D) :
    Smooth (normalizationDistinctToAmbient D 2 ≫ X.π) ∧
    IsProper (normalizationDistinctToAmbient D 2 ≫ X.π) := by
  have := (distinct D hD 2).1
  exact ⟨StackMHS.NCStrata.smooth X D hD 2 (by decide), inferInstance⟩
