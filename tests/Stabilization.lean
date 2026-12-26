import StackMHS.Descent.Stabilization

/-! Run via `lake env lean tests/Stabilization.lean`. -/

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

universe v u w

#check @surjective_pull_f
#check @injective_pull_H
#check @bijective_pull_H
#check @stableEquiv_natural
#check @stableLinearEquiv
#print axioms surjective_pull_f
#print axioms injective_pull_f
#print axioms injective_pull_H
#print axioms bijective_pull_H
#print axioms qisoLE_pull
#print axioms stableLevel_le
#print axioms stableEquiv
#print axioms stableEquiv_natural
#print axioms stableEquiv_trans
#print axioms stableFunctor
#print axioms stableLinearEquiv

example : stableLevel 0 0 = 1 := by decide
example : stableLevel 0 2 = 3 := by decide
example : stableLevel (-2) 2 = 5 := by decide
example : stableLevel 0 (-1) = 0 := by decide

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Cx.{w}) (X : SimplicialObject C)
  (hP : ∀ j : ℕ, (P.obj (op (X _⦋j⦌))).IsGE 0)

include hP in
example : Function.Bijective ((Cell.pull P (incl X (show 3 ≤ 8 by decide))).H 2) :=
  bijective_pull_H P X hP _ (by decide)

include hP in
example : Function.Injective ((Cell.pull P (incl X (show 3 ≤ 8 by decide))).H 3) :=
  injective_pull_H P X hP _ (by decide)
