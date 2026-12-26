import StackMHS.Hodge.Tensor

/-! Run via `lake env lean tests/Tensor.lean`. -/

open StackMHS StackMHS.MHS
open scoped TensorProduct

#check @isTensorProduct_tmulC
#check @MHS.tensor
#check @MHS.tensor_piece
#check @IsPure.tensor
#check @Hom.ofTensor
#check @Hom.tensorLeft_shortExact
#check @Hom.tensorRight_shortExact
#check @Hom.tensorTate

#print axioms isTensorProduct_tmulC
#print axioms baseChange_convSub
#print axioms conjSub_convSub
#print axioms MHS.tensor
#print axioms MHS.tensor_piece
#print axioms MHS.tensor_column
#print axioms IsPure.tensor
#print axioms Hom.ofTensor
#print axioms Hom.tensor
#print axioms Hom.tensor_comp
#print axioms Hom.tensorLeft_shortExact
#print axioms Hom.tensorRight_shortExact
#print axioms Hom.tensorComm_comp
#print axioms Hom.tensorAssocInv_comp
#print axioms Hom.tensorAssoc_comp
#print axioms Hom.tensorAssoc_natural
#print axioms Hom.tensorTateInv_comp
#print axioms Hom.tensorTate_comp
#print axioms Hom.tensorTate_natural
#print axioms Hom.tensorUnitRight_comp
#print axioms Hom.tensorUnitLeft_comp

example : ((tate (-1)).tensor (tate (-1))).IsPure 4 :=
  (isPure_tate (-1)).tensor (isPure_tate (-1))

example : ((tate 1).tensor (tate (-1))).IsPure 0 :=
  (isPure_tate 1).tensor (isPure_tate (-1))

example (x : ℚ) (m : ℤ) :
    Hom.tensorTate (tate 2) m (x ⊗ₜ[ℚ] (3 : ℚ)) = 3 * x := by
  rw [Hom.tensorTate_tmul, smul_eq_mul]

example (a b : ℂ) (x y : ℚ) :
    conjC _ (tmulC ℚ ℚ (a ⊗ₜ[ℚ] x) (b ⊗ₜ[ℚ] y)) =
      ((star a) * star b) ⊗ₜ[ℚ] (x ⊗ₜ[ℚ] y) := by
  rw [conjC_tmulC, conjC_tmul, conjC_tmul, tmulC_tmul]
  rfl

section
variable {U V Z : Type*}
  [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  {M : MHS U} {N : MHS V} {P : MHS Z}

example (f : M.Hom N) (g : N.Hom P) (hi : Function.Injective f.toLinearMap)
    (he : Function.Exact f.toLinearMap g.toLinearMap) (hs : Function.Surjective g.toLinearMap)
    (m n : ℤ) :
    Function.Exact ((f.tensor (Hom.id (tate m))).weightMap n)
      ((g.tensor (Hom.id (tate m))).weightMap n) :=
  Hom.weight_exact _ _ (Hom.tensorRight_shortExact (tate m) f g hi he hs).2.1 n

example (M : MHS U) (N : MHS V) (P : MHS Z) (x : U) (y : V) (z : Z) :
    Hom.tensorAssocInv M N P (x ⊗ₜ[ℚ] (y ⊗ₜ[ℚ] z)) = (x ⊗ₜ[ℚ] y) ⊗ₜ[ℚ] z := rfl

end
