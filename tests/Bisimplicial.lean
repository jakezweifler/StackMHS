import StackMHS.Descent.CommonRefinement

/-! Run via `lake env lean tests/Bisimplicial.lean`. -/

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.Bisimplicial
open scoped Simplicial

#check @Totalization.expandIso
#check @Totalization.bijective_pull_mapTrans
#check @augmentation
#check @bijective_pullS_augmentation
#check @comparisonS
#check @bijective_of_etale
#check @bijective_of_smooth
#print axioms Totalization.obj
#print axioms Totalization.mapTrans_natural
#print axioms Totalization.expandIso
#print axioms Totalization.expandIso_natural
#print axioms Totalization.expandIso_natural_trans
#print axioms Totalization.bijective_pull_mapTrans
#print axioms augmentation_natural
#print axioms SimplicialBetti.injective_pullS_augmentation
#print axioms bijective_pullS_augmentation
#print axioms comparisonS_natural
#print axioms bijective_comparisonS
#print axioms bijective_of_cech
#print axioms bijective_of_etale
#print axioms bijective_of_smooth

section Examples

variable {K : Type} [Field K] (s : K →+* ℂ)
    (a : ℤ) (X : SimplicialObject (SimplicialObject.Augmented (SchFT K)))
    (p : ℕ → Arrow (SchFT K))

example [∀ i, Surjective (p i).hom.hom] [∀ i, Etale (p i).hom.hom]
    (e : ∀ i, X _⦋i⦌ ≅ (p i).augmentedCechNerve) :
    Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ a X) :=
  bijective_of_etale (Sp.pt s) ℚ a X p e

example [∀ i, Surjective (p i).hom.hom] [∀ i, Smooth (p i).hom.hom]
    (e : ∀ i, X _⦋i⦌ ≅ (p i).augmentedCechNerve) :
    Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℤ a X) :=
  bijective_of_smooth (Sp.pt s) ℤ a X p e

/-- Constant family of split maps of spaces. -/
example {E B : TopCat.{0}} (f : E ⟶ B) (hf : SplitEpi f) :
    Function.Bijective (comparisonS (𝟭 TopCat) ℤ 3
      ((Functor.const SimplexCategoryᵒᵖ).obj (Arrow.mk f).augmentedCechNerve)) :=
  bijective_comparisonS (𝟭 TopCat) ℤ 3 _ fun _ q =>
    (SimplicialBetti.splitCechEquivS (𝟭 TopCat) ℤ q (Arrow.mk f) hf).bijective

end Examples

#check @transpose
#check @transpose_natural
#check @commonIso_natural
#check @transferS
#check @transferS_natural
#print axioms transpose_d
#print axioms transpose
#print axioms transpose_natural
#print axioms transpose_transpose
#print axioms commonIso_inv
#print axioms commonIso_natural
#print axioms transferS
#print axioms comparisonS_transferS
#print axioms transferS_symm
#print axioms transferS_natural

section Transpose

variable {C : Type*} [Category C] (Y : SimplicialObject (SimplicialObject C))

/-- Odd–odd transposition negates the corresponding summand. -/
example :
    (transpose 1 1 Y).hom.Row ⟨(1 : Fin 2), (1 : Fin 2)⟩ ⟨(1 : Fin 2), (1 : Fin 2)⟩
      (-FreeAddCommGroup.of (𝟙 _)) := by
  have h := transpose_hom_row 1 1 Y (1 : Fin 2) (1 : Fin 2)
  rw [show koszul (1 : Fin 2) (1 : Fin 2) = -1 from Cx.sign_one, neg_one_smul] at h
  exact h

/-- The same transposition in bidegree (1,2) keeps the sign. -/
example :
    (transpose 1 2 Y).hom.Row ⟨(1 : Fin 2), (2 : Fin 3)⟩ ⟨(2 : Fin 3), (1 : Fin 2)⟩
      (FreeAddCommGroup.of (𝟙 _)) := by
  have h := transpose_hom_row 1 2 Y (1 : Fin 2) (2 : Fin 3)
  rw [show koszul (1 : Fin 2) (2 : Fin 3) = 1 by decide, one_smul] at h
  exact h

end Transpose
