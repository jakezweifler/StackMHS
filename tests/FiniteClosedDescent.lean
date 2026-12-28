module

import StackMHS.Boundary.FiniteClosedDescentMHS
import StackMHS.Geometry.NCStrata

/-! Stable Čech descent for finite unramified maps, including an NC normalization. -/

open CategoryTheory AlgebraicGeometry Stacks.Divisors Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS StackMHS.Betti StackMHS.Descent StackMHS.Boundary.FiniteClosedDescent

#check @HasClosedPieces.exists_sft_cover
#check @bijective_comparison
#check @singularIso
#check @rowsIso
#check @rowsIso_natural

#print axioms HasClosedPieces.baseChange
#print axioms HasClosedPieces.along
#print axioms HasClosedPieces.of_sigma
#print axioms HasClosedPieces.exists_chart
#print axioms HasClosedPieces.exists_cover
#print axioms HasClosedPieces.exists_sft_cover
#print axioms finite_family
#print axioms cochain_zero
#print axioms primitive
#print axioms bijective_of_closed_pieces
#print axioms bijective_from_chart
#print axioms bijective_fromBase
#print axioms bijective_comparison
#print axioms cechEquiv
#print axioms schemeIso
#print axioms schemeIso_natural
#print axioms singularIso
#print axioms singularIso_hom
#print axioms singularIso_natural
#print axioms rowsIso
#print axioms rowsIso_hom
#print axioms rowsIso_natural

noncomputable section

variable {K : Type} [Field K] (X : SchFT K)
    (D : X.X.IdealSheafData)

private def normArrow (hD : IsNormalCrossingsDivisor D) : Arrow (SchFT K) := by
  have := (NCStrata.normalization D hD).1
  have : IsSFT (divisorNormalization D ≫ (X.closedSub D).π) := {}
  let W : SchFT K := ⟨_, divisorNormalization D ≫ (X.closedSub D).π⟩
  exact Arrow.mk (⟨divisorNormalization D, rfl⟩ : W ⟶ X.closedSub D)

/-- Descent to the singular divisor, without assuming that its branches are labelled. -/
example (s : K →+* ℂ) (n : ℤ) (hD : IsNormalCrossingsDivisor D) :
    (schemeFunctor s n).obj (op (X.closedSub D)) ≅
      (simplicialFunctor s n).obj (op (normArrow X D hD).cechNerve) := by
  obtain ⟨hf, hu, hs⟩ := NCStrata.normalization D hD
  have : IsFinite (normArrow X D hD).hom.hom := hf
  have : Unramified (normArrow X D hD).hom.hom := hu
  have : Surjective (normArrow X D hD).hom.hom := hs
  exact schemeIso s n (normArrow X D hD)
