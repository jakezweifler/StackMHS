module

public import StackMHS.Boundary.DualComplex
public import StackMHS.Hodge.GradedDual
public import StackMHS.Hodge.Category

/-!
# Algebraic reduction of the boundary comparison

For a rational chain complex, dualize an injection into one side of a perfect
pairing and apply the inverse Kronecker isomorphism. For augmented boundary
chains use degree zero for the augmentation and degree k + 1 for reduced degree k.

The application takes graded rational MHS families H and Hc, a perfect MHS
pairing into ℚ(−d) in complementary degrees, and a rational identification
of reduced cohomology with W₀ of Hc. The geometric construction of the chains,
the pairing and the weight-zero comparison are still separate obligations.
See Chan, Galatius and Payne, *Tropical curves, graph complexes, and top weight
cohomology of M_g*, §5, for the indexing of the boundary comparison.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module CategoryTheory

universe u v w

namespace StackMHS.Boundary

section Linear

variable {ι : Type*} {c : ComplexShape ι} {U V : Type*}
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  (K : HomologicalComplex (ModuleCat.{u} ℚ) c) (i : ι) [FiniteDimensional ℚ (K.X i)]
  (p : U →ₗ[ℚ] V →ₗ[ℚ] ℚ) (j : (dualComplex K).homology i →ₗ[ℚ] V)

/-- Transpose the comparison with cochains, then invert evaluation on homology. -/
def mapOfPairing : U →ₗ[ℚ] K.homology i :=
  (homologyDualEquiv K i).symm.toLinearMap.comp (j.dualMap.comp p)

theorem mapOfPairing_eval (x : U) (z : (dualComplex K).homology i) :
    homologyToDual K i (mapOfPairing K i p j x) z = p x (j z) :=
  DFunLike.congr_fun ((homologyDualEquiv K i).apply_symm_apply (j.dualMap (p x))) z

/-- Perfection and injectivity suffice. No weight filtration is needed for this implication. -/
theorem mapOfPairing_surjective (hp : p.IsPerfPair) (hj : Function.Injective j) :
    Function.Surjective (mapOfPairing K i p j) :=
  (homologyDualEquiv K i).symm.surjective.comp (surjective_restrict_of_perfect hp j hj)

end Linear

/-- Shift a reduced boundary degree into the augmented complex.
Only degrees at least −1 are allowed, so the shift never truncates. -/
def augmentedDegree (k : ℤ) (_hk : -1 ≤ k) : ℕ := (k + 1).toNat

@[simp] theorem augmentedDegree_cast (k : ℤ) (hk : -1 ≤ k) :
    (augmentedDegree k hk : ℤ) = k + 1 := Int.toNat_of_nonneg (by omega)

@[simp] theorem augmentedDegree_neg_one : augmentedDegree (-1) (by decide) = 0 := rfl

@[simp] theorem augmentedDegree_nat (k : ℕ) (hk : -1 ≤ (k : ℤ)) :
    augmentedDegree (k : ℤ) hk = k + 1 := by
  simp [augmentedDegree]

/-- The augmented chain complex places the empty face in degree 0. -/
abbrev reducedHomology (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (k : ℤ) (hk : -1 ≤ k) : Type u :=
  C.homology (augmentedDegree k hk)

/-- Reduced cohomology in degree k via the transpose complex in degree k + 1. -/
abbrev reducedCohomology (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) (k : ℤ) (hk : -1 ≤ k) : Type u :=
  (dualComplex C).homology (augmentedDegree k hk)

section Comparison

variable (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)
  (H : ℤ → MHSCat.{v}) (Hc : ℤ → MHSCat.{w}) (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  [FiniteDimensional ℚ (C.X (augmentedDegree k hk))]
  (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor (Hc (k + 1)).str)
    (MHS.tate (-(d : ℤ))))
  (e : reducedCohomology C k hk ≃ₗ[ℚ] (Hc (k + 1)).str.W 0)

/-- Dualize the weight-zero identification, using evaluation on rational homology. -/
def weightZeroDualEquiv :
    Dual ℚ ((Hc (k + 1)).str.W 0) ≃ₗ[ℚ] reducedHomology C k hk :=
  e.dualMap.trans (homologyDualEquiv C (augmentedDegree k hk)).symm

/-- Comparison from ordinary cohomology in degree 2d − k − 1 to reduced boundary
homology in degree k. The Tate line is identified with ℚ via its rational generator. -/
def comparison :
    H (2 * (d : ℤ) - k - 1) →ₗ[ℚ] reducedHomology C k hk :=
  (weightZeroDualEquiv C Hc k hk e).toLinearMap.comp (p.pairWeight 0).toLinearMap

/-- On a reduced cohomology class, the comparison is characterized by the given pairing. -/
theorem comparison_eval (x : H (2 * (d : ℤ) - k - 1)) (z : reducedCohomology C k hk) :
    homologyToDual C (augmentedDegree k hk) (comparison C H Hc d k hk p e x) z =
      p (x ⊗ₜ[ℚ] (e z : Hc (k + 1))) :=
  mapOfPairing_eval C (augmentedDegree k hk) (TensorProduct.curry p.toLinearMap)
    (((Hc (k + 1)).str.W 0).subtype.comp e.toLinearMap) x z

variable (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)
include hp

/-- Conditional algebraic boundary surjection. Smoothness, compactification,
descent and the geometric weight calculation must supply the stated inputs. -/
theorem comparison_surjective :
    Function.Surjective (comparison C H Hc d k hk p e) :=
  (weightZeroDualEquiv C Hc k hk e).surjective.comp (p.pairWeight_surjective hp 0)

/-- The kernel consists exactly of classes of weight at most 2d − 1. -/
theorem comparison_ker :
    LinearMap.ker (comparison C H Hc d k hk p e) =
      (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ) - 1) := by
  rw [comparison, LinearMap.ker_comp_of_ker_eq_bot _ (weightZeroDualEquiv C Hc k hk e).ker]
  exact p.pairWeight_ker hp (show 2 * (d : ℤ) + 0 = -2 * -(d : ℤ) by omega)

omit hp in
/-- The map is independent of the particular presentation of the trace as a tensor map
once its values against all classes in the comparison are fixed. -/
theorem comparison_unique
    (f : H (2 * (d : ℤ) - k - 1) →ₗ[ℚ] reducedHomology C k hk)
    (hf : ∀ x z, homologyToDual C (augmentedDegree k hk) (f x) z =
      p (x ⊗ₜ[ℚ] (e z : Hc (k + 1)))) :
    f = comparison C H Hc d k hk p e := by
  apply LinearMap.ext
  intro x
  apply (homologyDualEquiv C (augmentedDegree k hk)).injective
  exact LinearMap.ext fun z => (hf x z).trans (comparison_eval C H Hc d k hk p e x z).symm

variable (hN : (Hc (k + 1)).str.W (-1) = ⊥)

/-- With the explicit lower weight bound on Hc, the comparison identifies
the entire top graded piece with reduced boundary homology. -/
def topWeightBoundaryEquiv :
    Filtered.Graded (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology C k hk :=
  (MHS.topWeightEquiv p hp hN).trans (weightZeroDualEquiv C Hc k hk e)

theorem comparison_factorization :
    (topWeightBoundaryEquiv C H Hc d k hk p e hp hN).toLinearMap.comp
      ((H (2 * (d : ℤ) - k - 1)).str.projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound p hp hN)).toLinearMap =
      comparison C H Hc d k hk p e := by
  apply LinearMap.ext
  intro x
  rfl

end Comparison

end StackMHS.Boundary
