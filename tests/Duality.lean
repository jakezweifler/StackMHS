import StackMHS.Hodge.Duality

/-! Check pairings and triangles, including coevaluation on a two-dimensional space. -/

open scoped TensorProduct
open Module StackMHS StackMHS.MHS

#check @MHS.pairingEquiv
#check @MHS.tensorDual
#check @MHS.coevaluation_natural
#check @MHS.coevaluation_evaluation
#check @MHS.evaluation_coevaluation
#print axioms StackMHS.dualBaseChange_curry
#print axioms StackMHS.dualBaseChange_dualDistrib
#print axioms MHS.evaluation
#print axioms MHS.pairingEquiv
#print axioms MHS.dualDistrib_bijective
#print axioms MHS.dualDistribInv_comp
#print axioms MHS.tensorDual_comp
#print axioms MHS.coevaluation
#print axioms MHS.coevaluation_evaluation
#print axioms MHS.evaluation_coevaluation
#print axioms MHS.coevaluation_natural

example (m : ℤ) (q : ℚ) :
    (tate m).evaluation ((LinearMap.id : Dual ℚ ℚ) ⊗ₜ[ℚ] q) = q := rfl

example {U : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U] (M : MHS U) :
    pairingEquiv M.dual M M.evaluation = Hom.id M.dual := Hom.ext rfl

example : (tateSpace (ℚ × ℚ) 0).coevaluation 1 =
    ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] LinearMap.fst ℚ ℚ ℚ +
    ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] LinearMap.snd ℚ ℚ ℚ := by
  let M := tateSpace (ℚ × ℚ) 0
  have hinj : Function.Injective (M.tensorDual M).toLinearMap :=
    Function.LeftInverse.injective (g := (M.tensorDualInv M).toLinearMap)
      (fun x => congrArg (fun f => Hom.toLinearMap f x) (M.tensorDualInv_comp M))
  apply hinj
  apply TensorProduct.ext'
  intro φ x
  change M.tensorDual M (M.coevaluation 1) (φ ⊗ₜ[ℚ] x) = _
  simp only [map_add, LinearMap.add_apply, tensorDual_coevaluation, tensorDual_tmul,
    LinearMap.fst_apply, LinearMap.snd_apply, mul_one]
  have hx : x.1 • ((1, 0) : ℚ × ℚ) + x.2 • ((0, 1) : ℚ × ℚ) = x := by
    ext <;> simp
  simpa only [map_add, map_smul, smul_eq_mul, mul_comm] using congrArg φ hx.symm
