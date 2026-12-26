import StackMHS.Weights.ProjectiveDetector

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

-- A single cover works in every degree, even if X has singularities.
example {K : Type} [Field K] [CharZero K] (X : SchFT K) [IsProjective X.π] :
    ∃ (Y : SchFT K) (p : Y ⟶ X), Smooth Y.π ∧ IsProjective Y.π ∧
      IsProper p.hom ∧ Surjective p.hom ∧
        ∀ (s : K →+* ℂ) (i : ℤ), LinearMap.ker (schemePull s i p).toLinearMap =
          (schemeMHS s i X).W (i - 1) := by
  have := IsProjective.isProper X.π
  exact (hasProjectiveDetector_of_projective X).exists_pullback_kernel

#check @MHS.Hom.ker_eq_weight_of_top_injective
#check @HasProjectiveDetector.excision
#check @HasProjectiveDetector.exists_pullback_kernel
#print axioms MHS.Hom.ker_eq_weight_of_top_injective
#print axioms HasProjectiveDetector.smooth
#print axioms properExcision_cover
#print axioms HasProjectiveDetector.excision
#print axioms hasProjectiveDetector_of_projective
#print axioms HasProjectiveDetector.exists_pullback_kernel
