module

public import StackMHS.Hodge.Pure

/-!
# Maps of Tate structures

The strictness theorem for weights separates distinct Tate twists, even
in the direction in which weight preservation alone imposes no condition.
Endomorphisms of a fixed Tate object are exactly the rational scalars.
-/

@[expose] public noncomputable section

namespace StackMHS.MHS

variable {m n : ℤ}

/-- There are no nonzero morphisms between distinct Tate structures.
At the lower of the two weights the source and target steps are ⊥ and ⊤
in some order. Strictness forces the range to be zero in either case. -/
theorem Hom.tate_eq_zero_of_ne (f : Hom (tate m) (tate n)) (h : m ≠ n) :
    f.toLinearMap = 0 :=
  f.eq_zero_of_pure (isPure_tate m) (isPure_tate n) (by omega)

/-- Every rational map between spaces of the same single type is an MHS morphism. -/
def tateMap {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (m : ℤ) (f : U →ₗ[ℚ] V) :
    Hom (tateSpace U m) (tateSpace V m) where
  toLinearMap := f
  mapW i := by simp only [tateSpace]; split <;> simp
  mapF p := by simp only [tateSpace]; split <;> simp

/-- Multiplication by a rational scalar preserves both filtrations. -/
def tateScalar (m : ℤ) (a : ℚ) : Hom (tate m) (tate m) :=
  tateMap m (a • LinearMap.id)

@[simp] theorem tateScalar_toLinearMap (m : ℤ) (a : ℚ) :
    (tateScalar m a).toLinearMap = a • LinearMap.id := rfl

@[simp] theorem tateScalar_apply (m : ℤ) (a x : ℚ) : tateScalar m a x = a * x := rfl

@[simp] theorem tateScalar_one (m : ℤ) : tateScalar m 1 = Hom.id (tate m) := by
  apply Hom.ext
  simp

@[simp] theorem tateScalar_comp (m : ℤ) (a b : ℚ) :
    (tateScalar m a).comp (tateScalar m b) = tateScalar m (a * b) := by
  apply Hom.ext
  apply LinearMap.ext
  intro x
  change a * (b * x) = a * b * x
  exact (mul_assoc ..).symm

/-- Evaluation at 1 determines the scalar of an endomorphism. -/
theorem Hom.tate_end_eq_smul_id (f : Hom (tate m) (tate m)) :
    f.toLinearMap = (f 1) • LinearMap.id := by
  apply LinearMap.ext_ring
  change f 1 = f 1 * 1
  exact (mul_one _).symm

/-- Endomorphisms of ℚ(m) are in bijection with rational numbers. -/
def tateEndEquiv (m : ℤ) : Hom (tate m) (tate m) ≃ ℚ where
  toFun f := f 1
  invFun := tateScalar m
  left_inv f := Hom.ext f.tate_end_eq_smul_id.symm
  right_inv a := by simp

@[simp] theorem tateEndEquiv_apply (f : Hom (tate m) (tate m)) :
    tateEndEquiv m f = f 1 := rfl

@[simp] theorem tateEndEquiv_symm_apply (m : ℤ) (a : ℚ) :
    (tateEndEquiv m).symm a = tateScalar m a := rfl

/-- Exactly which rational maps lift to morphisms ℚ(m) → ℚ(n). -/
theorem tate_hom_iff (f : ℚ →ₗ[ℚ] ℚ) :
    (∃ g : Hom (tate m) (tate n), g.toLinearMap = f) ↔ m = n ∨ f = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact or_iff_not_imp_left.mpr g.tate_eq_zero_of_ne
  · rintro (rfl | rfl)
    · refine ⟨tateScalar _ (f 1), LinearMap.ext_ring ?_⟩
      exact mul_one _
    · exact ⟨⟨0, fun _ => by simp, fun _ => by simp⟩, rfl⟩

/-- Neither direction between ℚ(0) and ℚ(−1) admits a nonzero morphism. -/
theorem tate_zero_neg_one :
    (∀ f : Hom (tate 0) (tate (-1)), f.toLinearMap = 0) ∧
    (∀ g : Hom (tate (-1)) (tate 0), g.toLinearMap = 0) :=
  ⟨fun f => f.tate_eq_zero_of_ne (by decide), fun g => g.tate_eq_zero_of_ne (by decide)⟩

end StackMHS.MHS
