module

import StackMHS.Boundary.Union

/-! Mayer–Vietoris, sign conventions and consequences on the actual groups. -/

open AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti

open BinaryClosedCover

#check @BinaryClosedCover.mk
#check @properExcision
#check @excision
#check @exact_difference_connecting
#check @weight_exact
#check @graded_exact
#check @d_zero
#check @d_one
#check @unionOneEquiv
#check @union_higher_bot
#check @shiftWeightZero
#check @relative_higher_bot
#print axioms properExcision
#print axioms excision
#print axioms exact_restrict_difference
#print axioms exact_difference_connecting
#print axioms exact_connecting_restrict
#print axioms weight_exact
#print axioms graded_exact
#print axioms d_zero
#print axioms d_one
#print axioms restrict_injective
#print axioms edgeDelta_ker
#print axioms edgeDelta_surjective
#print axioms unionOneEquiv
#print axioms unionOneEquiv_apply
#print axioms union_higher_bot
#print axioms shiftWeightZero
#print axioms shiftWeightZero_apply
#print axioms relative_higher_bot

set_option linter.concreteInstances false

noncomputable section

variable {K : Type} [Field K] [Geo.Mixed] {Z X : SchFT K} (C : BinaryClosedCover Z)
  (s : K →+* ℂ) (u : Z ⟶ X)

/-- Two restrictions of a global class agree on the overlap. -/
example (x : H0 s Z) :
    C.difference s 0 (C.restrict s 0 x) = 0 :=
  (C.exact_restrict_difference s 0).apply_apply_eq_zero x

/-- A right-hand class on its own contributes with positive sign. -/
example (a : H0 s C.right) :
    C.difference s 0 (0, a) = pullH ℚ (C.toRight.an (Sp.pt s)) 0 a := by
  rw [C.difference_apply]
  change singularPull s 0 C.toRight a - singularPull s 0 C.toLeft 0 = _
  rw [map_zero, sub_zero, singularPull_toLinearMap]

/-- In the relative degree shift, smoothness of Z is not required. -/
example [Smooth X.π] [IsQuasiProjective X.π] :
    (singularMHS s 1 Z).W 0 ≃ₗ[ℚ] (relativeMHS s 2 u).W 0 :=
  shiftWeightZero s u 1 2 rfl (by decide)

include C in
example [IsQuasiProjective Z.π] [Smooth C.left.π] [Smooth C.right.π] [Smooth C.overlap.π] :
    (singularMHS s 2 Z).W 0 = ⊥ :=
  C.union_higher_bot s 2 le_rfl
