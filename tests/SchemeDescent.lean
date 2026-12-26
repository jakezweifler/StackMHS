import StackMHS.Descent.Scheme

/-! Run via `lake env lean tests/SchemeDescent.lean`. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialBetti
open StackMHS.Descent.SchemeDescent

#check @Realization.bijective_of_realized_cech
#check @Realization.bijective_of_cech
#check @anFunctor_preservesFiniteLimits
#check @surjective_pt
#check @an_localSections_etale
#check @an_localSections_smooth
#check @bijective_of_cech
#check @bijective_of_etale
#check @bijective_of_smooth
#print axioms Realization.cechIso
#print axioms Realization.rowExact_iso
#print axioms Realization.kernelAcyclic_iso
#print axioms Realization.bijective_of_realized_cech
#print axioms Realization.bijective_of_cech
#print axioms an_isPullback
#print axioms anFunctor_preservesFiniteLimits
#print axioms surjective_pt
#print axioms an_surjective
#print axioms an_localSections_etale
#print axioms an_localSections_smooth
#print axioms bijective_of_cech
#print axioms bijective_of_etale
#print axioms bijective_of_smooth
#print axioms etaleEquiv
#print axioms smoothEquiv
#print axioms cechEquiv_natural

noncomputable section

variable {K : Type} [Field K] (s : K →+* ℂ)
    (i : ℤ) (X : SimplicialObject.Augmented (SchFT K)) (p : Arrow (SchFT K))

example : PreservesFiniteLimits (SFT.anFunctor (Sp.pt s)) := inferInstance

example (e : X ≅ p.augmentedCechNerve)
    (h : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map p.hom)) :
    Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X) :=
  bijective_of_cech (Sp.pt s) ℚ i X p e h

example [Surjective p.hom.hom] [Etale p.hom.hom] (e : X ≅ p.augmentedCechNerve) :
    Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X) :=
  bijective_of_etale (Sp.pt s) ℚ i X p e

example [Surjective p.hom.hom] [Smooth p.hom.hom] :
    cohom ℤ (p.right.pt (Sp.pt s)) i ≃ₗ[ℤ] HB (Sp.pt s) ℤ p.cechNerve i :=
  smoothEquiv (Sp.pt s) ℤ i p

/-- The identity cover gives the ordinary cohomology, in any degree. -/
example (A : SchFT K) :
    cohom ℚ (A.pt (Sp.pt s)) i ≃ₗ[ℚ] HB (Sp.pt s) ℚ (Arrow.mk (𝟙 A)).cechNerve i := by
  letI : Surjective (Arrow.mk (𝟙 A)).hom.hom := inferInstanceAs (Surjective (𝟙 A.X))
  letI : Etale (Arrow.mk (𝟙 A)).hom.hom := inferInstanceAs (Etale (𝟙 A.X))
  exact etaleEquiv (Sp.pt s) ℚ i (Arrow.mk (𝟙 A))

end
