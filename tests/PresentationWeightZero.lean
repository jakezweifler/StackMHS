module

import StackMHS.Boundary.PresentationWeightZero

open AlgebraicGeometry CategoryTheory Opposite StackMHS StackMHS.Boundary
open NCAtlas

#check @stackWeightZeroEquiv
#check @comparePair
#check @stackInjection
#print axioms relativeIso
#print axioms stackWeightZeroEquiv
#print axioms comparePair
#print axioms stackInjection
#print axioms stackInjection_injective
#print axioms range_stackInjection
#print axioms stackInjection_apply

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom]
    [IsSFT A.groupoid.arrows.hom] [Smooth A.groupoid.objects.hom] (k : ℤ) (hk : -1 ≤ k)

noncomputable example :
    reducedCohomology A.boundary.chains k hk ≃ₗ[ℚ]
      (Presentation.Pair.cohomology (RingHom.id ℂ) (k+1) A.presentationPair).str.W 0 :=
  A.stackWeightZeroEquiv k hk

example : Function.Injective (A.stackInjection k hk) := A.stackInjection_injective k hk
