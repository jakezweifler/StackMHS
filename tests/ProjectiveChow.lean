import StackMHS.Weights.ProjectiveChow

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence StackMHS.Geometry

example (n : ℕ) (S : Scheme.{0}) : IsQuasiProjective (projectiveSpaceOver n S ↘ S) :=
  have := projectiveSpaceOver_projective n S
  IsProjective.isQuasiProjective _

-- Arbitrary smooth proper X. No connectedness or dimension hypotheses.
example {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K) [IsProper X.π] [Smooth X.π] :
    ∃ (Y : SchFT K) (p : Y ⟶ X), Smooth Y.π ∧ IsProjective Y.π ∧
      IsProper p.hom ∧ Surjective p.hom := by
  let : CharZero K := s.charZero
  obtain ⟨Y,p,_,_,hs,hY,hp,hd,_⟩ := exists_smooth_projective_modification X
  exact ⟨Y,p,hs,hY,hp,hd⟩

#check @projectiveSpaceIso
#check @projectiveSpaceOverIso
#check @exists_chow_modification
#check @exists_projective_modification
#check @exists_smooth_projective_modification
#check @induction_proper
#print axioms projCoeffIso
#print axioms projectiveSpaceIso
#print axioms projectiveSpaceOverIso
#print axioms projectiveSpaceOverIso_fst
#print axioms projectiveSpaceOver_projective
#print axioms exists_chow_modification
#print axioms exists_projective_modification
#print axioms exists_smooth_projective_modification
#print axioms exists_projective_excision
#print axioms induction_proper
