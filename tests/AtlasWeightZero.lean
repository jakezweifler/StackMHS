module

import StackMHS.Boundary.AtlasWeightZero

open AlgebraicGeometry CategoryTheory Opposite StackMHS StackMHS.Boundary
open NCAtlas

#check @NCAtlas.reducedWeightZeroEquiv
#check @NCAtlas.injection
#check @NCAtlas.injection_injective
#check @NCAtlas.range_injection
#print axioms ambientCells
#print axioms rowCells_face
#print axioms rowCells_augmentation
#print axioms signedOrdinary
#print axioms comparisonOfVanishing
#print axioms rows_vanish
#print axioms ambient_vanish
#print axioms weightZeroEquiv
#print axioms reducedWeightZeroEquiv
#print axioms injection
#print axioms injection_injective
#print axioms range_injection

variable (A : NCAtlas (Sp ℂ))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom]

-- Actual relative cohomology, including the augmentation kernel in degree -1.
noncomputable example :
    reducedCohomology A.boundary.chains (-1) (by decide) ≃ₗ[ℚ]
      ((Betti.SimplicialPair.cohomology (RingHom.id ℂ) 0).obj
        (op (Arrow.mk A.immersion))).str.W 0 := by
  simpa using A.reducedWeightZeroEquiv (-1) (by decide)

-- In degree zero this is the cokernel of restriction to the divisor.
example : Function.Injective (A.injection 0 (by decide)) :=
  A.injection_injective 0 (by decide)

example (k : ℤ) (hk : -1 ≤ k) :
    LinearMap.range (A.injection k hk) =
      ((Betti.SimplicialPair.cohomology (RingHom.id ℂ) (k+1)).obj
        (op (Arrow.mk A.immersion))).str.W 0 := A.range_injection k hk
