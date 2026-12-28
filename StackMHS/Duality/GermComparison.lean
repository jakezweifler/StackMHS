module

public import StackMHS.Descent.InvariantRows
public import StackMHS.Duality.GermSumBasic
public import StackMHS.Betti.Cell.Devissage

/-!
# Rational Betti cohomology and invariant cochains of germs

The map from singular cochains to germs is an objectwise quasi-isomorphism.
With positive row exactness one can thus compute the rational Betti groups
of an étale nerve on invariant germs on the chart itself.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum

universe u v

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{0})

def diagram : Cᵒᵖ ⥤ Cx.{0} where
  obj X := cochains (F.obj X.unop)
  map f := pull (F.map f.unop).hom
  map_id X := by rw [unop_id, F.map_id]; exact pull_id
  map_comp f g := by rw [unop_comp, F.map_comp]; exact pull_comp _ _

instance : Cx.ScalarF ℚ (diagram F) where
  scalar X := (inferInstance : (cochains (F.obj X.unop)).Scalar ℚ)
  linear _ := Zone.pullZ_linear ℚ _ (Zone.preOne _)

def toGerms : via F ℚ ⟶ diagram F where
  app X := Zone.toAll ℚ (F.obj X.unop)
  naturality _ _ f := (Zone.pull_toAll (F.map f.unop).hom).symm

variable (X : SimplicialObject.Augmented C)

abbrev invCx := (invariantRows (diagram F) X).cx

instance stable : (invariantRows (diagram F) X).Stable ℚ :=
  (Cx.Hom.linear_rat (horizontal (diagram F) X 0)).semi.stable_ker

theorem total_qiso (A : Cell C) : (A.cohTrans (toGerms F)).Qiso :=
  A.qiso_cohTrans fun _ => Zone.qiso_toAll

theorem inv_bijective {a : ℤ} {n : ℕ} (h : PositiveRows (diagram F) X)
    (ha : a < (n : ℤ)) : Function.Bijective ((fromInvariant (diagram F) X n).H a) :=
  bijective_fromInvariant (diagram F) X h (b := 0) (fun _ => Zone.isGE) (by omega)

/-- Both arrows into the totalization of the germ complex are isomorphisms
in the stable range. This uses the actual singular cochain comparison. -/
def compareAt {a : ℤ} {n : ℕ} (h : PositiveRows (diagram F) X)
    (ha : a < (n : ℤ)) : (invCx F X).H a ≃ₗ[ℚ] (obj n X.left).HS F ℚ a :=
  (LinearEquiv.ofBijective ((fromInvariant (diagram F) X n).H a).toRatLinearMap
    (inv_bijective F X h ha)).trans
    (LinearEquiv.ofBijective (((obj n X.left).cohTrans (toGerms F)).H a).toRatLinearMap
      (total_qiso F _ a)).symm

def compare (h : PositiveRows (diagram F) X) (a : ℤ) :
    (invCx F X).H a ≃ₗ[ℚ] SimplicialBetti.HS F ℚ X.left a :=
  compareAt F X h (by simpa only [add_zero] using
    (show a < (stableLevel 0 a : ℤ) + 0 from stableLevel_le.mp le_rfl))

end StackMHS.Betti.GermSum
