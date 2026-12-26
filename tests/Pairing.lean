import StackMHS.Hodge.GradedDual
import StackMHS.Hodge.Biproduct

/-! Audit the exact hypotheses and test a pairing with two nonzero graded pieces. -/

open scoped TensorProduct
open Module StackMHS StackMHS.MHS

#check @surjective_restrict_of_perfect
#check @MHS.pairingTateEquiv
#check @Hom.weight_pairing_eq
#check @MHS.weightZero_shortExact
#check @MHS.weightZero_surjective
#check @Hom.isPerfPair_grWeightPairing
#check @MHS.grWeightDual_natural
#check @MHS.topWeightEquiv
#check @MHS.topWeight_factorization
#print axioms StackMHS.surjective_restrict_of_perfect
#print axioms MHS.pairingTateEquiv
#print axioms MHS.isPerfPair_twistedEvaluation
#print axioms Hom.curryTateInv_comp
#print axioms Hom.weight_pairing_eq
#print axioms Hom.weight_top_iff
#print axioms MHS.weightZero_shortExact
#print axioms MHS.weightZero_surjective
#print axioms Hom.isPerfPair_grWeightPairing
#print axioms MHS.grWeightDual_bijective
#print axioms MHS.grWeightDual_natural
#print axioms MHS.grWeightDualInv_comp
#print axioms MHS.topWeight_bound
#print axioms MHS.topWeightEquiv
#print axioms MHS.topWeightToDualZeroInv_comp
#print axioms MHS.topWeight_factorization

namespace PairingExample

noncomputable section

/-- W₀ is the first coordinate. The quotient by it has weight two. -/
def E := (tate 0).prod (tate (-1))

theorem nonnegative : E.W (-1) = ⊥ := by
  ext v
  simp [E, Prod.ext_iff]

def A := E.dual.twist (-1)
def P : Hom (A.tensor E) (tate (-1)) := E.twistedEvaluation (-1)

theorem perfect : (TensorProduct.curry P.toLinearMap).IsPerfPair :=
  E.isPerfPair_twistedEvaluation (-1)

def e₁ : E.W 0 := ⟨(1, 0), by simp [E]⟩

def e₁dual : A.W (2 * 1) := ⟨LinearMap.fst ℚ ℚ ℚ, by
  rw [topWeight_bound (d := 1) P perfect nonnegative]
  exact Submodule.mem_top⟩

example : Function.Surjective (P.pairWeight 0).toLinearMap :=
  weightZero_surjective (d := 1) P perfect

example : LinearMap.ker (P.pairWeight 0).toLinearMap = A.W 1 :=
  P.pairWeight_ker (i := 2) (j := 0) perfect (by decide)

example : LinearMap.snd ℚ ℚ ℚ ∈ A.W 1 := by
  rw [P.mem_weight_iff_pairing_zero perfect (show 1 + 0 = -2 * (-1) - 1 by decide)]
  intro y hy
  change y.2 = 0
  simpa [E] using hy

example : LinearMap.fst ℚ ℚ ℚ ∉ A.W 1 := by
  rw [P.mem_weight_iff_pairing_zero perfect (show 1 + 0 = -2 * (-1) - 1 by decide)]
  intro h
  exact one_ne_zero (h e₁ e₁.property)

example : topWeightEquiv (d := 1) P perfect nonnegative
    ((Filtered.previous A.W (2 * 1)).mkQ e₁dual) e₁ = 1 := rfl

end
end PairingExample
