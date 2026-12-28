module

import StackMHS.Boundary.NormalizedRelative

/-! Relative cohomology of the actual simplicial pair in every augmented degree. -/

open CategoryTheory AlgebraicGeometry Opposite StackMHS StackMHS.Betti
open StackMHS.Boundary StackMHS.Boundary.NormalizedRelative
open scoped Simplicial

#check @zeroEquiv
#check @oneEquiv
#check @positiveEquiv
#check @absoluteEquiv
#check @ordinaryEquiv

#print axioms projection_injective
#print axioms relative_zero_pure
#print axioms zeroEquiv
#print axioms zeroEquiv_apply
#print axioms deltaZero_ker
#print axioms delta_surjective
#print axioms oneEquiv
#print axioms oneEquiv_apply
#print axioms positiveEquiv
#print axioms term_d
#print axioms shiftIso
#print axioms initial_d
#print axioms vertex_cycles
#print axioms initial_cycles
#print axioms augmentationKernel
#print axioms vertexQuotient
#print axioms absoluteEquiv
#print axioms ordinaryEquiv

noncomputable section

-- Exactness describes the kernel in degree −1 of the reduced complex
-- even if the ambient stack is singular or disconnected.
example {K : Type} [Field K] (s : K →+* ℂ) {X Z : SimplicialObject (SchFT K)}
    (u : Z ⟶ X) :
    ((SimplicialPair.cohomology s 0).obj (op (Arrow.mk u))).str.W 0 ≃ₗ[ℚ]
      LinearMap.ker (Descent.SimplicialBetti.pullB (Sp.pt s) ℚ 0 u) :=
  zeroEquiv s u

-- The positive-degree comparison uses the actual connecting morphism.
example {K : Type} [Field K] (s : K →+* ℂ) {X Z : SimplicialObject (SchFT K)}
    (u : Z ⟶ X) (h : ∀ n : ℕ, 0 < n → (simplicialMHS s n X).W 0 = ⊥)
    (x : (simplicialMHS s 1 Z).W 0) :
    (positiveEquiv s u h 1 2 rfl (by decide) x).val =
      (MHSCat.hom ((SimplicialPair.connecting s 1 (show (1 : ℤ) + 1 = 2 by rfl)).app
        (op (Arrow.mk u)))).toLinearMap x.val := rfl
