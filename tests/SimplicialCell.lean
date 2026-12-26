import StackMHS.Descent.Truncation

/-! Run via `lake env lean tests/SimplicialCell.lean`. -/

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

universe v u w

#check @boundary_succ
#check @functor
#check @incl_natural
#check @restriction
#check @truncations
#check @cochainTower

#print axioms boundary_succ
#print axioms boundary_comp_boundary
#print axioms boundary_natural
#print axioms functor
#print axioms zeroNatIso
#print axioms cochains
#print axioms incl_mono
#print axioms incl_natural
#print axioms truncations
#print axioms val_pull_incl
#print axioms cochainTower

variable {C : Type u} [Category.{v} C] (X : SimplicialObject C)

example : (obj 2 X).d (1 : Fin 3) (0 : Fin 3) =
    FreeAddCommGroup.of (X.δ (0 : Fin 2)) - FreeAddCommGroup.of (X.δ (1 : Fin 2)) :=
  boundary_one X

example : ZArrow.comp ((obj 2 X).d (2 : Fin 3) (1 : Fin 3))
    ((obj 2 X).d (1 : Fin 3) (0 : Fin 3)) = 0 :=
  boundary_comp_boundary X 2 1 0

example (A : C) : boundary ((Functor.const SimplexCategoryᵒᵖ).obj A) 1 0 = 0 := by
  rw [boundary_one]
  exact sub_self _

example : Mono (incl X (show 0 ≤ 3 by decide)) := inferInstance

example (P : Cᵒᵖ ⥤ Cx.{w}) :
    restriction P (show 2 ≤ 4 by decide) ≫ restriction P (show 0 ≤ 2 by decide) =
      restriction P (show 0 ≤ 4 by decide) :=
  restriction_trans P _ _
