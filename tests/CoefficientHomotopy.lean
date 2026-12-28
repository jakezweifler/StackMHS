module

import StackMHS.Boundary.CoefficientHomotopy

open CategoryTheory StackMHS.Boundary CoefficientDiagram

#check CoefficientDiagram.mk
#check eval_injective
#check mem_alternating
#check d_apply
#check average_apply
#check operate
#check homotopy
#check averageHomotopy
#check signedHomotopyEquiv
#check signedIso
#check quasiIso_inclusion

#print axioms eval_injective
#print axioms mem_alternating
#print axioms d_sq
#print axioms average_d
#print axioms eval_operate
#print axioms homotopy
#print axioms averageHomotopy
#print axioms signedHomotopyEquiv
#print axioms signedIso
#print axioms quasiIso_inclusion

universe u

/-- The original tuple diagram has a coefficient diagram of functions. -/
private abbrev functions (T : TupleDiagram.{u}) : CoefficientDiagram.{u} where
  obj n := ModuleCat.of ℚ (T.Cell n → ℚ)
  map f := { toFun := fun x => x ∘ T.pull f, map_add' := fun _ _ => rfl,
             map_smul' := fun _ _ => rfl }
  map_id x := funext fun c => congrArg x (T.pull_id c)
  map_comp f g x := funext fun c => congrArg x (T.pull_comp f g c)

example (T : TupleDiagram.{u}) (n : ℕ) (x : T.Cell n → ℚ) :
    (functions T).d n x = T.branches.d n x := by
  rw [d_apply]
  funext c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rfl

example (D : CoefficientDiagram.{u}) (n : ℕ) :
    (D.signedIso n).hom = HomologicalComplex.homologyMap D.inclusion n := rfl
