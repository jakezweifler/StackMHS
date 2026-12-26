module

public import StackMHS.Hodge.Duality
public import StackMHS.Hodge.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Rigidity of rational mixed Hodge structures

The right dual is the rational dual equipped with the annihilator filtrations.
Use the evaluation and coevaluation in `Hodge.Duality`, transporting the Tate
generator along the universe lift in the tensor unit. The braiding realizes the
same object as a left dual.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory
open scoped TensorProduct

universe u

namespace StackMHS.MHSCat

/-- The rational dual with its dual mixed Hodge structure. -/
def dualObj (X : MHSCat.{u}) : MHSCat.{u} := of X.str.dual

/-- Evaluation with values in the monoidal unit. -/
def evaluation (X : MHSCat.{u}) : dualObj X ⊗ X ⟶ 𝟙_ MHSCat.{u} :=
  (tateUp 0).comp X.str.evaluation

/-- The tensor corresponding to the identity map of the underlying space. -/
def coevaluation (X : MHSCat.{u}) : 𝟙_ MHSCat.{u} ⟶ X ⊗ dualObj X :=
  X.str.coevaluation.comp (tateDown 0)

@[simp] theorem evaluation_tmul (X : MHSCat.{u}) (φ : Module.Dual ℚ X) (x : X) :
    evaluation X (φ ⊗ₜ[ℚ] x) = ULift.up (φ x) := rfl

@[simp] theorem coevaluation_apply (X : MHSCat.{u}) (q : ULift.{u} ℚ) :
    coevaluation X q = X.str.coevaluation q.down := rfl

/-- Evaluating and contracting at the left unitor cancels the universe lift. -/
theorem evaluation_leftUnitor (X : MHSCat.{u}) :
    evaluation X ▷ dualObj X ≫ (λ_ (dualObj X)).hom =
      ofHom ((MHS.Hom.tensorUnitLeft X.str.dual).comp
        (X.str.evaluation.tensor (MHS.Hom.id X.str.dual))) :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Evaluating and contracting at the right unitor cancels the universe lift. -/
theorem evaluation_rightUnitor (X : MHSCat.{u}) :
    X ◁ evaluation X ≫ (ρ_ X).hom =
      ofHom ((MHS.Hom.tensorUnitRight X.str).comp
        ((MHS.Hom.id X.str).tensor X.str.evaluation)) :=
  hom_ext (TensorProduct.ext' fun _ _ => rfl)

/-- Both triangle equalities for evaluation and coevaluation of a rational MHS. -/
@[instance_reducible] def exactPairing (X : MHSCat.{u}) : ExactPairing X (dualObj X) where
  coevaluation' := coevaluation X
  evaluation' := evaluation X
  coevaluation_evaluation' := by
    rw [Iso.eq_comp_inv, ← Iso.inv_comp_eq_id, Category.assoc, Category.assoc,
      evaluation_leftUnitor]
    apply hom_ext
    apply LinearMap.ext
    intro φ
    exact congrArg (fun f : MHS.Hom X.str.dual X.str.dual => f φ)
      X.str.evaluation_coevaluation
  evaluation_coevaluation' := by
    rw [Iso.eq_comp_inv, ← Iso.inv_comp_eq_id, Category.assoc, Category.assoc,
      evaluation_rightUnitor]
    apply hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun f : MHS.Hom X.str X.str => f x)
      X.str.coevaluation_evaluation

/-- The ordinary vector-space dual is simultaneously a left and a right dual. -/
instance rigidCategory : RigidCategory MHSCat.{u} where
  rightDual X := { rightDual := dualObj X, exact := exactPairing X }
  leftDual X := by
    letI := exactPairing X
    exact { leftDual := dualObj X, exact := exactPairing_swap X (dualObj X) }

/-- Internal Hom is tensoring by the rational Hodge dual. -/
instance monoidalClosed : MonoidalClosed MHSCat.{u} :=
  monoidalClosedOfLeftRigidCategory _

variable {X Y : MHSCat.{u}}

/-- The categorical right transpose is the ordinary dual of a Hodge morphism. -/
theorem hom_rightAdjointMate (f : X ⟶ Y) : hom (rightAdjointMate f) = (hom f).dual := by
  apply MHS.Hom.ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact congrArg (fun g : dualObj Y ⊗ X ⟶ 𝟙_ MHSCat.{u} => (g (φ ⊗ₜ[ℚ] x)).down)
    (rightAdjointMate_comp_evaluation f)

/-- The categorical left transpose agrees with the right transpose. -/
theorem hom_leftAdjointMate (f : X ⟶ Y) : hom (leftAdjointMate f) = (hom f).dual := by
  apply MHS.Hom.ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact congrArg (fun g : X ⊗ dualObj Y ⟶ 𝟙_ MHSCat.{u} => (g (x ⊗ₜ[ℚ] φ)).down)
    (leftAdjointMate_comp_evaluation f)

theorem ihom_obj (X Y : MHSCat.{u}) : (ihom X).obj Y = dualObj X ⊗ Y := rfl

/-- On the elementary tensor φ ⊗ y the closed evaluation sends x to φ(x)y. -/
@[simp] theorem ihom_ev_tmul (x : X) (φ : Module.Dual ℚ X) (y : Y) :
    (ihom.ev X).app Y (x ⊗ₜ[ℚ] (φ ⊗ₜ[ℚ] y)) = φ x • y := rfl

instance ihom_preservesFiniteLimits (X : MHSCat.{u}) :
    CategoryTheory.Limits.PreservesFiniteLimits (ihom X) :=
  tensorLeft_preservesFiniteLimits (dualObj X)

instance ihom_preservesFiniteColimits (X : MHSCat.{u}) :
    CategoryTheory.Limits.PreservesFiniteColimits (ihom X) :=
  tensorLeft_preservesFiniteColimits (dualObj X)

end StackMHS.MHSCat
