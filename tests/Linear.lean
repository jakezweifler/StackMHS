import StackMHS

/-! Re-run with `lake env lean tests/Linear.lean`. This checks the public interface. -/

open StackMHS StackMHS.MHS

#check @Hom.strictW
#check @Hom.strictF
#check @Hom.weight_shortExact
#check @Hom.grWeight_shortExact
#check @Hom.hodge_shortExact
#print MHS
#print Hom
#print axioms StackMHS.strict_of_complexification
#print axioms Hom.strictW
#print axioms Hom.strictF
#print axioms Hom.strictG
#print axioms Hom.strictWF
#print axioms Hom.weight_shortExact
#print axioms Hom.grWeight_shortExact
#print axioms Hom.hodge_shortExact
#print axioms MHS.tate

example : (tate 0).W 0 = ⊤ ∧ (tate (-1)).W 0 = ⊥ ∧ (tate (-1)).F 1 = ⊤ := by simp

example (n : ℤ) : (Hom.id (tate (-1))).weightMap n = LinearMap.id := by simp

namespace FilteredExample

open StackMHS.Filtered

abbrev Plane := ℚ × ℚ
def axis : Submodule ℚ Plane := LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)
def W (n : ℤ) : Submodule ℚ Plane := if n < 0 then ⊥ else if n < 2 then axis else ⊤

theorem mono : Monotone W := by
  intro i j hij
  unfold W
  split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

example (n : ℤ) :
    Function.Exact (levelMap (strict_subtype W axis).preserves n)
      (levelMap (strict_mkQ W axis).preserves n) :=
  (induced_quotient_shortExact W axis n).2.1

example (n : ℤ) :
    Function.Exact (gradedMap (strict_subtype W axis).preserves n)
      (gradedMap (strict_mkQ W axis).preserves n) :=
  (graded_induced_quotient_shortExact mono axis n).2.1

def vertical : W 2 := ⟨(0, 1), by simp [W]⟩

example : (previous W 2).mkQ vertical ≠ 0 := by
  rw [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
  change (0, (1 : ℚ)) ∉ W (2 - 1)
  norm_num [W, axis]

end FilteredExample

#check @StackMHS.MHS.ofMixedComplex
#check @Hom.kernel_existsUnique
#check @Hom.cokernel_existsUnique
#check @MHS.isPure_grWeight
#check @Hom.eq_zero_of_pure
#print axioms MHS.ofMixedComplex
#print axioms IsSub.sub
#print axioms IsSub.quotient
#print axioms Hom.isSub_ker
#print axioms Hom.isSub_range
#print axioms Hom.cokernel
#print axioms IsSub.weight_shortExact
#print axioms Hom.kernel_existsUnique
#print axioms Hom.cokernel_existsUnique
#print axioms MHS.grWeight
#print axioms MHS.isPure_grWeight
#print axioms Hom.grWeightHom
#print axioms Hom.grWeightHom_comp
#print axioms Hom.eq_zero_of_pure
#print axioms tate_zero_neg_one
#print axioms tateEndEquiv
#print axioms twist_tate
#print axioms IsPure.twist

example {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (M : MHS V)
    (n k : ℤ) :
    Function.Exact ((M.isSub_W n).inclusion.weightMap k)
      ((M.isSub_W n).projection.weightMap k) :=
  ((M.isSub_W n).weight_shortExact k).2.1

example (f : Hom (tate 0) (tate (-1))) : f.toLinearMap = 0 := tate_zero_neg_one.1 f
example (f : Hom (tate (-1)) (tate 0)) : f.toLinearMap = 0 := tate_zero_neg_one.2 f

example : (tateScalar (-1) 2).comp (tateScalar (-1) 3) = tateScalar (-1) 6 := by
  rw [tateScalar_comp]
  congr 1
  decide +kernel

example : ((tate 0).twist (-1)).IsPure 2 := by
  rw [twist_tate, zero_add]
  exact isPure_tate (-1)

example : ((tate (-1)).grWeight 2).IsPure 2 := isPure_grWeight _ _

#check @Hom.inverse
#check @Hom.coimageToImage
#print axioms Hom.inverse
#print axioms Hom.inverse_comp
#print axioms Hom.comp_inverse
#print axioms Hom.coimageToImage_eq
#print axioms Hom.imageToCoimage_comp
#print axioms Hom.coimageToImage_comp
#print axioms Hom.factorization

example {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {M : MHS U} {N : MHS V}
    (f : Hom M N) : f.coimageToImage.comp f.imageToCoimage = Hom.id f.image :=
  f.coimageToImage_comp
