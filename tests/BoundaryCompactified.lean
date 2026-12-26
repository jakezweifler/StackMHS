module

import StackMHS.Boundary.Compactified

/-! Test the compactification-based H_c comparison on its actual carrier. -/

open AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti

#check @Compactified.weightEquiv
#check @Compactified.nonnegative
#check @Compactified.weightZeroEquiv
#check @Compactified.comparison_surjective
#check @Compactified.comparison_ker
#check @Compactified.topWeightEquiv
#print axioms Compactified.weightEquiv
#print axioms Compactified.nonnegative
#print axioms Compactified.weightZeroEquiv
#print axioms Compactified.comparison_eval
#print axioms Compactified.comparison_surjective
#print axioms Compactified.comparison_ker
#print axioms Compactified.topWeightEquiv
#print axioms Compactified.comparison_factorization

set_option linter.concreteInstances false

noncomputable section

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) {U : SchFT K}
  [Nonempty (Compactification U)] (A : Compactification U)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] [Smooth A.boundary.π]

/-- The model uses precisely the canonical cohomology group. -/
example : reducedCohomology (Compactified.branches s A).chains 0 (by decide) ≃ₗ[ℚ]
    (compactSupport s 1 U).str.W 0 :=
  Compactified.weightZeroEquiv s A 0 (by decide)

/-- At k = 0 the trace pairs ordinary degree 2d−1 with compact degree 1. -/
example (d : ℕ)
    (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - 1) U).tensor (compactSupport s 1 U).str)
      (MHS.tate (-(d : ℤ))))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    Nonempty (Filtered.Graded (singularMHS s (2 * (d : ℤ) - 1) U).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (Compactified.branches s A).chains 0 (by decide)) :=
  ⟨Compactified.topWeightEquiv s A d 0 (by decide) p hp⟩
