import StackMHS.Weights.ProjectiveDetection

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

-- The simultaneous kernel result for arbitrary proper X.
example (X : SchFT K) [IsProper X.π] :
    ∃ (Y : SchFT K) (p : Y ⟶ X), Smooth Y.π ∧ IsProjective Y.π ∧
      IsProper p.hom ∧ Surjective p.hom ∧
        ∀ i : ℤ, LinearMap.ker (schemePull s i p).toLinearMap = (schemeMHS s i X).W (i - 1) := by
  let : CharZero K := s.charZero
  obtain ⟨Y,p,hY,prY,hp,hs,hk⟩ := exists_smooth_projective_kernel X
  exact ⟨Y,p,hY,prY,hp,hs,hk s⟩

-- Purity for a projective scheme gives an injection on the whole group.
example (X : SchFT K) [Smooth X.π] [IsProjective X.π] :
    ∃ (Y : SchFT K) (p : Y ⟶ X), Smooth Y.π ∧ IsProjective Y.π ∧
      IsProper p.hom ∧ Surjective p.hom ∧ Function.Injective (schemePull s i p).toLinearMap := by
  have := IsProjective.isProper X.π
  exact (proper_pure_iff_projective_injective s i X).mp (scheme_pure s i X)

#check @hasProjectiveDetector_of_proper
#check @exists_smooth_projective_kernel
#check @proper_mem_weight_iff_projective
#check @proper_pure_iff_projective_injective
#check @compactSupport_exists_smooth_projective_kernel
#print axioms hasProjectiveDetector_of_proper
#print axioms exists_smooth_projective_kernel
#print axioms proper_mem_weight_iff_projective
#print axioms proper_mem_weight_iff_quasiProjective
#print axioms proper_pure_iff_projective_injective
#print axioms compactSupportAmbientPull_mono
#print axioms compactSupport_exists_smooth_projective_kernel
