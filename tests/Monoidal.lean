import StackMHS.Hodge.Monoidal

/-! Run via `lake env lean tests/Monoidal.lean`. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open StackMHS
open scoped TensorProduct

noncomputable section

universe u

#check @MHSCat.monoidalCategory
#check @MHSCat.symmetricCategory
#check @MHSCat.tensorLeft_shortExact
#check @MHSCat.tensorRight_exact
#check @MHSCat.forgetBraided

#print axioms MHSCat.monoidalCategory
#print axioms MHSCat.symmetricCategory
#print axioms MHSCat.monoidalPreadditive
#print axioms MHSCat.monoidalLinear
#print axioms MHSCat.tensorLeft_shortExact
#print axioms MHSCat.tensorRight_shortExact
#print axioms MHSCat.tensorLeft_exact
#print axioms MHSCat.tensorRight_exact
#print axioms MHSCat.forgetBraided

example : SymmetricCategory MHSCat.{u} := inferInstance
example : MonoidalLinear ℚ MHSCat.{u} := inferInstance
example : MHSCat.forget.{0}.Braided := inferInstance

example (X : MHSCat.{u}) : (tensorRight X).Linear ℚ := inferInstance
example (X : MHSCat.{u}) : PreservesFiniteLimits (tensorLeft X) := inferInstance
example (X : MHSCat.{u}) : PreservesFiniteColimits (tensorRight X) := inferInstance

example (X : MHSCat.{u}) (x : X) :
    (ρ_ X).hom (x ⊗ₜ[ℚ] (ULift.up 2 : ULift.{u} ℚ)) = (2 : ℚ) • x := rfl

example : ((MHSCat.tateLine.{u} (-1) ⊗ MHSCat.tateLine.{u} 1).str).IsPure 0 :=
  (MHSCat.isPure_tateLine (-1)).tensor (MHSCat.isPure_tateLine 1)

example (X Y : MHSCat.{u}) : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y

example (X : MHSCat.{u}) {A : Submodule ℚ X} (h : X.str.IsSub A) (Y : MHSCat.{u}) :
    ((MHSCat.substructureComplex h).map (tensorLeft Y)).ShortExact :=
  MHSCat.tensorLeft_shortExact _ _ (MHSCat.substructure_shortExact h)
