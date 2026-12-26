import StackMHS.Hodge.Rigid

/-! Run via `lake env lean tests/Rigid.lean`. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open StackMHS
open scoped TensorProduct

noncomputable section
universe u

#check @MHSCat.exactPairing
#check @MHSCat.rigidCategory
#check @MHSCat.monoidalClosed
#check @MHSCat.hom_leftAdjointMate
#check @MHSCat.hom_rightAdjointMate
#print axioms MHSCat.exactPairing
#print axioms MHSCat.rigidCategory
#print axioms MHSCat.monoidalClosed
#print axioms MHSCat.hom_leftAdjointMate
#print axioms MHSCat.hom_rightAdjointMate
#print axioms MHSCat.ihom_ev_tmul
#print axioms MHSCat.ihom_preservesFiniteColimits

example : RigidCategory MHSCat.{u} := inferInstance
example : MonoidalClosed MHSCat.{u} := inferInstance
example (X : MHSCat.{u}) : PreservesFiniteColimits (ihom X) := inferInstance
example (X Y : MHSCat.{u}) (f : X ⟶ Y) (φ : Module.Dual ℚ Y) (x : X) :
    (show Module.Dual ℚ X from (MHSCat.hom (rightAdjointMate f)) φ) x = φ (f x) := by
  rw [MHSCat.hom_rightAdjointMate]
  rfl

example (X : MHSCat.{u}) (φ : Module.Dual ℚ X) (x : X) :
    (ε_ X (Xᘁ)) (φ ⊗ₜ[ℚ] x) = ULift.up (φ x) := rfl

example (X Y : MHSCat.{u}) (x : X) (φ : Module.Dual ℚ X) (y : Y) :
    (ihom.ev X).app Y (x ⊗ₜ[ℚ] (φ ⊗ₜ[ℚ] y)) = φ x • y := by
  exact MHSCat.ihom_ev_tmul x φ y
