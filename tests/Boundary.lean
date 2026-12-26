import StackMHS.Boundary.Reduction

/-! Audit of the algebraic reduction and an augmented two-point example. -/

open Module CategoryTheory StackMHS StackMHS.Boundary

#check @cohomologyDualEquiv
#check @homologyDualEquiv_natural
#check @mapOfPairing_surjective
#check @comparison_surjective
#check @comparison_ker
#check @topWeightBoundaryEquiv
#check @comparison_factorization
#print axioms Boundary.dualComplex
#print axioms Boundary.cohomologyToDual_bijective
#print axioms Boundary.homologyToDual_isPerfPair
#print axioms Boundary.homologyDualEquiv
#print axioms Boundary.cohomologyDualEquiv_natural
#print axioms Boundary.homologyDualEquiv_natural
#print axioms Boundary.mapOfPairing_surjective
#print axioms Boundary.comparison_eval
#print axioms Boundary.comparison_unique
#print axioms Boundary.comparison_surjective
#print axioms Boundary.comparison_ker
#print axioms Boundary.topWeightBoundaryEquiv
#print axioms Boundary.comparison_factorization

example : augmentedDegree (-1) (by decide) = 0 := rfl
example : augmentedDegree 0 (by decide) = 1 := rfl
example : augmentedDegree 1 (by decide) = 2 := rfl

section Indices

variable (C : ChainComplex (ModuleCat ℚ) ℕ) (H Hc : ℤ → MHSCat)

/-- At d = 2 and k = −1 the source is H⁴ and the second group is Hc⁰. -/
example [FiniteDimensional ℚ (C.X 0)]
    (p : MHS.Hom ((H 4).str.tensor (Hc 0).str) (MHS.tate (-2)))
    (e : ((dualComplex C).homology 0) ≃ₗ[ℚ] (Hc 0).str.W 0)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    ∃ f : H 4 →ₗ[ℚ] C.homology 0, Function.Surjective f := by
  let : FiniteDimensional ℚ (C.X (augmentedDegree (-1) (by decide))) :=
    ‹FiniteDimensional ℚ (C.X 0)›
  have h := comparison_surjective C H Hc 2 (-1) le_rfl
  exact ⟨_, h p e hp⟩

/-- At d = 2 and k = 1 the source is H² and the second group is Hc². -/
example [FiniteDimensional ℚ (C.X 2)]
    (p : MHS.Hom ((H 2).str.tensor (Hc 2).str) (MHS.tate (-2)))
    (e : ((dualComplex C).homology 2) ≃ₗ[ℚ] (Hc 2).str.W 0)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    ∃ f : H 2 →ₗ[ℚ] C.homology 2, Function.Surjective f := by
  have hk : (-1 : ℤ) ≤ 1 := by decide
  let : FiniteDimensional ℚ (C.X (augmentedDegree 1 hk)) :=
    ‹FiniteDimensional ℚ (C.X 2)›
  have h := comparison_surjective C H Hc 2 1 hk
  exact ⟨_, h p e hp⟩

end Indices

namespace TwoPoints

noncomputable section

/-- Two vertices, no edges, and augmentation by the sum of coefficients. -/
abbrev X : ℕ → ModuleCat ℚ
  | 0 => ModuleCat.of ℚ ℚ
  | 1 => ModuleCat.of ℚ (ℚ × ℚ)
  | _ + 2 => ModuleCat.of ℚ (Fin 0 → ℚ)

def d : ∀ n : ℕ, X (n + 1) ⟶ X n
  | 0 => ModuleCat.ofHom (LinearMap.fst ℚ ℚ ℚ + LinearMap.snd ℚ ℚ ℚ)
  | _ + 1 => 0

abbrev C : ChainComplex (ModuleCat ℚ) ℕ :=
  ChainComplex.of X d (by intro n; simp [d])

local instance : FiniteDimensional ℚ (C.X 1) :=
  inferInstanceAs (FiniteDimensional ℚ (ℚ × ℚ))

theorem vertices :
    ∃ x : C.cycles 1, C.iCycles 1 x = ((1, -1) : ℚ × ℚ) := by
  apply exists_cycle
  have h : (ComplexShape.down ℕ).next 1 = 0 := (ComplexShape.down ℕ).next_eq' rfl
  rw [h]
  exact add_neg_cancel (1 : ℚ)

theorem firstProjection :
    ∃ z : (dualComplex C).cycles 1, (dualComplex C).iCycles 1 z = LinearMap.fst ℚ ℚ ℚ := by
  apply exists_cycle
  have h : (ComplexShape.down ℕ).symm.next 1 = 2 :=
    (ComplexShape.down ℕ).symm.next_eq' rfl
  rw [h]
  apply LinearMap.ext
  intro y
  rfl

/-- The difference of the vertices pairs to 1 with the first coordinate. -/
theorem nonzero :
    ∃ x : reducedHomology C 0 (by decide), ∃ z : reducedCohomology C 0 (by decide),
      homologyDualEquiv C 1 x z = 1 ∧ x ≠ 0 := by
  obtain ⟨x, hx⟩ := vertices
  obtain ⟨z, hz⟩ := firstProjection
  have h : homologyDualEquiv C 1 (C.homologyπ 1 x) ((dualComplex C).homologyπ 1 z) = 1 := by
    rw [homologyDualEquiv_apply, hx, hz]
    rfl
  refine ⟨_, _, h, ?_⟩
  intro e
  change C.homologyπ 1 x = (0 : C.homology 1) at e
  rw [e, map_zero, LinearMap.zero_apply] at h
  exact zero_ne_one h

/-- Test the whole algebraic comparison with the two-point cochain space
given type (0,0) and its twisted dual as the ordinary input. -/
abbrev Z := (dualComplex C).homology 1

local instance : FiniteDimensional ℚ Z := by
  let : FiniteDimensional ℚ ((dualComplex C).X 1) :=
    inferInstanceAs (FiniteDimensional ℚ (Dual ℚ (ℚ × ℚ)))
  exact finiteDimensional_homology _ _

def Hc (_ : ℤ) : MHSCat := MHSCat.of (MHS.tateSpace Z 0)
def H (_ : ℤ) : MHSCat := MHSCat.of ((Hc 1).str.dual.twist (-1))

def trace : MHS.Hom ((H 1).str.tensor (Hc 1).str) (MHS.tate (-1)) :=
  (Hc 1).str.twistedEvaluation (-1)

def e : Z ≃ₗ[ℚ] (Hc 1).str.W 0 where
  toFun z := ⟨z, by change z ∈ (⊤ : Submodule ℚ Z); exact Submodule.mem_top⟩
  invFun z := z.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

local instance : FiniteDimensional ℚ (C.X (augmentedDegree 0 (by decide))) :=
  inferInstanceAs (FiniteDimensional ℚ (ℚ × ℚ))

/-- Every homology class is the image of its evaluation functional. -/
example (x : C.homology 1) :
    comparison C H Hc 1 0 (by decide) trace e (homologyToDual C 1 x) = x := by
  apply (homologyDualEquiv C 1).injective
  apply LinearMap.ext
  intro z
  exact comparison_eval C H Hc 1 0 (by decide) trace e (homologyToDual C 1 x) z

end
end TwoPoints
