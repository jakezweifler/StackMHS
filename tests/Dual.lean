import StackMHS.Hodge.Dual

/-! Regression tests for duality and both filtration index shifts. -/

open Module StackMHS StackMHS.MHS

#check @MHS.dual
#check @MHS.dual_piece
#check @MHS.dual_twist
#check @Hom.dual_shortExact
#check @MHS.toDoubleDual_natural
#print axioms StackMHS.baseChange_dualAnnihilator
#print axioms StackMHS.conjSub_annihilatorℂ
#print axioms MHS.dual
#print axioms MHS.dual_piece
#print axioms MHS.isPure_dual_iff
#print axioms MHS.dual_twist
#print axioms MHS.dualTateToTate_bijective
#print axioms Hom.dual_shortExact
#print axioms MHS.toDoubleDual_natural
#print axioms MHS.fromDoubleDual_comp
#print axioms MHS.dual_toDoubleDual_comp

example : (tate (-1)).dual.IsPure (-2) := by
  rw [isPure_dual_iff]
  exact isPure_tate (-1)

example : (tate (-1)).dual.W (-3) = ⊥ ∧ (tate (-1)).dual.W (-2) = ⊤ ∧
    (tate (-1)).dual.F (-1) = ⊤ ∧ (tate (-1)).dual.F 0 = ⊥ := by
  simp only [dual_W, dual_F, tate_W, tate_F]
  norm_num

example (φ : Dual ℚ ℚ) (m : ℤ) (a : ℚ) :
    dualTateToTate m ((tateScalar m a).dual φ) = a * dualTateToTate m φ := by
  simp only [dualTateToTate_apply, Hom.dual_apply, tateScalar_apply, mul_one]
  simpa using φ.map_smul a (1 : ℚ)

example (v : ℚ × ℚ) :
    (tateSpace (ℚ × ℚ) 0).toDoubleDual v (LinearMap.snd ℚ ℚ ℚ) = v.2 := rfl

example (m : ℤ) (v : ℚ × ℚ) :
    (tateMap m (LinearMap.fst ℚ ℚ ℚ)).dual (LinearMap.id : Dual ℚ ℚ) v = v.1 := rfl

example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (M : MHS V) (m : ℤ) :
    (M.grWeight m).dual.IsPure (-m) := (M.isPure_grWeight m).dual
