module

import StackMHS.Geometry.NCStrataPower

open CategoryTheory AlgebraicGeometry Stacks.Divisors StackMHS.NCStrata
open StackMHS.Boundary.Ordered

#check finiteDistinct
#check smooth_fibrePowerProj_of_distinct
#check smoothAmbientDistinct
#check smoothAmbientPower

#print axioms StackMHS.NCStrata.finiteDistinct
#print axioms StackMHS.NCStrata.etale_delete_repeat
#print axioms StackMHS.NCStrata.smooth_fibrePowerProj_of_distinct
#print axioms StackMHS.NCStrata.smoothAmbientDistinctSucc
#print axioms StackMHS.NCStrata.smoothAmbientDistinct
#print axioms StackMHS.NCStrata.smoothAmbientPower

-- All ordered distinct branch spaces, including the augmentation, are smooth proper
-- when the ambient is. Degree zero uses the ambient scheme and no boundary condition.
example {K : Type} [Field K] [CharZero K] (X : SchFT K) [IsProper X.π] [Smooth X.π]
    (D : X.X.IdealSheafData) (hD : IsNormalCrossingsDivisor D) (n : ℕ) :
    let ν := divisorNormalization D ≫ D.subschemeι
    Smooth ((distinctOpen ν n).ι ≫ fibrePowerProj ν n ≫ X.π) ∧
    IsProper ((distinctOpen ν n).ι ≫ fibrePowerProj ν n ≫ X.π) := by
  intro ν
  have := (StackMHS.NCStrata.normalization D hD).2.1
  have : Unramified ν := unramified_divisorNormalizationToAmbient D
  have : IsFinite ν := isFinite_divisorNormalizationToAmbient D
  have := finiteDistinct ν n
  refine ⟨smoothAmbientDistinct X D hD n, ?_⟩
  rw [← Category.assoc]
  infer_instance

-- Repetition is allowed in the Čech model.
example {K : Type} [Field K] [CharZero K] (X : SchFT K)
    (D : X.X.IdealSheafData) (hD : IsNormalCrossingsDivisor D) :
    Smooth (fibrePowerProj (divisorNormalization D ≫ D.subschemeι) 3 ≫ X.π) :=
  smoothAmbientPower X D hD 2
