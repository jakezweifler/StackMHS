module

public import StackMHS.Hodge.Pairing

/-!
# Duality on weight graded pieces

A perfect pairing into ℚ(m) induces a perfect pairing on grᵢ and grⱼ for
i + j = −2m. Restrict to Wᵢ and Wⱼ, descend both arguments, and apply
strictness to identify the radical in each argument with the preceding step.
For m = 0 and the evaluation pairing this identifies the graded pieces of a
dual. For a Poincaré pairing and nonnegative weights in the second argument,
it identifies the top graded piece of the first with the twisted dual of W₀.

All assertions concern algebraic consequences of a given pairing. No geometric
existence, perfection or weight bound is assumed implicitly.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module

namespace StackMHS.MHS

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : MHS U} {N : MHS V} {i j m : ℤ}

namespace Hom

variable (p : Hom (M.tensor N) (tate m)) (hij : i + j = -2 * m)

/-- The induced pairing on complementary weight graded pieces. -/
def grWeightPairing : Hom ((M.grWeight i).tensor (N.grWeight j)) (tate m) :=
  (p.comp ((M.isSub_W i).inclusion.tensor (N.isSub_W j).inclusion)).descPairing
    (M.isSub_previous i) (N.isSub_previous j)
    (fun x hx y => p.pairing_zero_of_weight_lt (show i - 1 + j < -2 * m by omega)
      (show (x : U) ∈ M.W (i - 1) from hx) y.property)
    (fun x y hy => p.pairing_zero_of_weight_lt (show i + (j - 1) < -2 * m by omega)
      x.property (show (y : V) ∈ N.W (j - 1) from hy))

@[simp] theorem grWeightPairing_apply (x : M.W i) (y : N.W j) :
    p.grWeightPairing hij
      ((Filtered.previous M.W i).mkQ x ⊗ₜ[ℚ] (Filtered.previous N.W j).mkQ y) =
        p ((x : U) ⊗ₜ[ℚ] (y : V)) := rfl

theorem flip_grWeightPairing :
    (p.grWeightPairing hij).flipPairing =
      p.flipPairing.grWeightPairing (show j + i = -2 * m by omega) := by
  apply Hom.ext
  apply TensorProduct.ext'
  intro y x
  obtain ⟨y, rfl⟩ := (Filtered.previous N.W j).mkQ_surjective y
  obtain ⟨x, rfl⟩ := (Filtered.previous M.W i).mkQ_surjective x
  rfl

variable (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)
include hp

/-- A class in the left radical has a representative in the preceding weight step. -/
theorem grWeightPairing_injective :
    Function.Injective (TensorProduct.curry (p.grWeightPairing hij).toLinearMap) := by
  rw [← LinearMap.ker_eq_bot, ← le_bot_iff]
  intro x hx
  obtain ⟨x, rfl⟩ := (Filtered.previous M.W i).mkQ_surjective x
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change (x : U) ∈ M.W (i - 1)
  rw [p.mem_weight_iff_pairing_zero hp (show i - 1 + j = -2 * m - 1 by omega)]
  intro y hy
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) ((Filtered.previous N.W j).mkQ ⟨y, hy⟩)

/-- A perfect pairing remains perfect on every pair of complementary weight grades. -/
theorem isPerfPair_grWeightPairing :
    (TensorProduct.curry (p.grWeightPairing hij).toLinearMap).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective (p.grWeightPairing_injective hij hp)
  change Function.Injective (TensorProduct.curry (p.grWeightPairing hij).flipPairing.toLinearMap)
  rw [flip_grWeightPairing]
  exact p.flipPairing.grWeightPairing_injective _ (p.isPerfPair_flipPairing hp)

end Hom

/-- The nth graded piece of the dual identifies with the dual of the opposite
graded piece. The induced map is evaluation on representatives. -/
def grWeightDual (M : MHS U) (n : ℤ) :
    Hom (M.dual.grWeight n) (M.grWeight (-n)).dual :=
  (M.evaluation.grWeightPairing (show n + -n = -2 * 0 by omega)).curryDual

@[simp] theorem grWeightDual_apply (M : MHS U) (n : ℤ)
    (φ : M.dual.W n) (x : M.W (-n)) :
    M.grWeightDual n ((Filtered.previous M.dual.W n).mkQ φ)
      ((Filtered.previous M.W (-n)).mkQ x) = (φ : Dual ℚ U) x := rfl

theorem grWeightDual_bijective (M : MHS U) (n : ℤ) :
    Function.Bijective (M.grWeightDual n).toLinearMap :=
  (M.evaluation.isPerfPair_grWeightPairing (show n + -n = -2 * 0 by omega)
    M.isPerfPair_evaluation).bijective_left

/-- Inverse in mixed Hodge structures to the graded duality comparison. -/
def grWeightDualInv (M : MHS U) (n : ℤ) :
    Hom (M.grWeight (-n)).dual (M.dual.grWeight n) :=
  (M.grWeightDual n).inverse (M.grWeightDual_bijective n)

@[simp] theorem grWeightDualInv_comp (M : MHS U) (n : ℤ) :
    (M.grWeightDualInv n).comp (M.grWeightDual n) = Hom.id (M.dual.grWeight n) :=
  (M.grWeightDual n).inverse_comp _

@[simp] theorem grWeightDual_comp (M : MHS U) (n : ℤ) :
    (M.grWeightDual n).comp (M.grWeightDualInv n) = Hom.id (M.grWeight (-n)).dual :=
  (M.grWeightDual n).comp_inverse _

/-- Naturality of the graded duality comparison. -/
theorem grWeightDual_natural (f : Hom M N) (n : ℤ) :
    (M.grWeightDual n).comp (f.dual.grWeightHom n) =
      (f.grWeightHom (-n)).dual.comp (N.grWeightDual n) := by
  apply Hom.ext
  apply LinearMap.ext
  intro φ
  obtain ⟨φ, rfl⟩ := (Filtered.previous N.dual.W n).mkQ_surjective φ
  apply LinearMap.ext
  intro x
  obtain ⟨x, rfl⟩ := (Filtered.previous M.W (-n)).mkQ_surjective x
  rfl

/-- At the bottom of a filtration the quotient map Wⱼ → grⱼ is bijective. -/
theorem weightProjection_bijective_of_bot (N : MHS V) (j : ℤ) (hN : N.W (j - 1) = ⊥) :
    Function.Bijective (N.isSub_previous j).projection.toLinearMap := by
  change Function.Bijective (Filtered.previous N.W j).mkQ
  refine ⟨?_, (Filtered.previous N.W j).mkQ_surjective⟩
  rw [← LinearMap.ker_eq_bot, Submodule.ker_mkQ, Filtered.previous, hN]
  rw [Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype]

/-- If the ith step is the whole space, project the whole structure onto grᵢ. -/
def projectTopWeight (M : MHS U) (i : ℤ) (hM : M.W i = ⊤) : Hom M (M.grWeight i) :=
  (M.isSub_previous i).projection.comp
    ((Hom.id M).liftSub (M.isSub_W i) (by rw [hM]; exact le_top))

@[simp] theorem projectTopWeight_apply (M : MHS U) (i : ℤ) (hM : M.W i = ⊤) (x : M.W i) :
    M.projectTopWeight i hM x = (Filtered.previous M.W i).mkQ x := rfl

theorem projectTopWeight_surjective (M : MHS U) (i : ℤ) (hM : M.W i = ⊤) :
    Function.Surjective (M.projectTopWeight i hM).toLinearMap := by
  intro z
  obtain ⟨x, rfl⟩ := (Filtered.previous M.W i).mkQ_surjective z
  exact ⟨x, rfl⟩

namespace Hom

variable (p : Hom (M.tensor N) (tate m)) (hij : i + j = -2 * m)

/-- Pair a weight grade with the full complementary weight step. -/
def grWeightToDualStep : Hom (M.grWeight i) ((N.isSub_W j).sub.dual.twist m) :=
  ((N.isSub_previous j).projection.dual.twist m).comp (p.grWeightPairing hij).curryTate

@[simp] theorem grWeightToDualStep_apply (x : M.W i) (y : N.W j) :
    p.grWeightToDualStep hij ((Filtered.previous M.W i).mkQ x) y =
      p ((x : U) ⊗ₜ[ℚ] (y : V)) := rfl

/-- Restriction of a top-weight pairing factors through the top weight quotient. -/
theorem pairWeight_factor (hM : M.W i = ⊤) :
    (p.grWeightToDualStep hij).comp (M.projectTopWeight i hM) = p.pairWeight j := by
  apply Hom.ext
  rfl

theorem grWeightToDualStep_bijective (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)
    (hN : N.W (j - 1) = ⊥) :
    Function.Bijective (p.grWeightToDualStep hij).toLinearMap := by
  have h := N.weightProjection_bijective_of_bot j hN
  have hb : Function.Bijective (N.isSub_previous j).projection.toLinearMap.dualMap :=
    ⟨LinearMap.dualMap_injective_of_surjective h.surjective,
      LinearMap.dualMap_surjective_of_injective h.injective⟩
  exact hb.comp (p.isPerfPair_grWeightPairing hij hp).bijective_left

end Hom

section Poincare

variable {d : ℤ} (p : Hom (M.tensor N) (tate (-d)))

/-- The map gr₂d M → (W₀ N)∨(−d) defined by a Poincaré pairing. -/
def topWeightToDualZero : Hom (M.grWeight (2 * d)) ((N.isSub_W 0).sub.dual.twist (-d)) :=
  p.grWeightToDualStep (show 2 * d + 0 = -2 * -d by omega)

@[simp] theorem topWeightToDualZero_apply (x : M.W (2 * d)) (y : N.W 0) :
    topWeightToDualZero p ((Filtered.previous M.W (2 * d)).mkQ x) y =
      p ((x : U) ⊗ₜ[ℚ] (y : V)) := rfl

variable (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) (hN : N.W (-1) = ⊥)

include hp hN in
/-- Nonnegative weights of N imply weights at most 2d on its Poincaré partner. -/
theorem topWeight_bound : M.W (2 * d) = ⊤ :=
  (p.weight_top_iff hp (show 2 * d + 0 = -2 * -d by omega)).mpr hN

include hp hN in
theorem topWeightToDualZero_bijective : Function.Bijective (topWeightToDualZero p).toLinearMap :=
  p.grWeightToDualStep_bijective (show 2 * d + 0 = -2 * -d by omega) hp hN

/-- Rational top weight identification, with the period normalization forgotten. -/
def topWeightEquiv : Filtered.Graded M.W (2 * d) ≃ₗ[ℚ] Dual ℚ (N.W 0) :=
  LinearEquiv.ofBijective (topWeightToDualZero p).toLinearMap (topWeightToDualZero_bijective p hp hN)

@[simp] theorem topWeightEquiv_apply (x : M.W (2 * d)) (y : N.W 0) :
    topWeightEquiv p hp hN ((Filtered.previous M.W (2 * d)).mkQ x) y =
      p ((x : U) ⊗ₜ[ℚ] (y : V)) := rfl

/-- The inverse map respects both filtrations. -/
def topWeightToDualZeroInv :
    Hom ((N.isSub_W 0).sub.dual.twist (-d)) (M.grWeight (2 * d)) :=
  (topWeightToDualZero p).inverse (topWeightToDualZero_bijective p hp hN)

@[simp] theorem topWeightToDualZeroInv_comp :
    (topWeightToDualZeroInv p hp hN).comp (topWeightToDualZero p) = Hom.id (M.grWeight (2 * d)) :=
  (topWeightToDualZero p).inverse_comp _

@[simp] theorem topWeightToDualZero_comp :
    (topWeightToDualZero p).comp (topWeightToDualZeroInv p hp hN) =
      Hom.id ((N.isSub_W 0).sub.dual.twist (-d)) :=
  (topWeightToDualZero p).comp_inverse _

/-- The weight-zero surjection is precisely projection followed by the identification. -/
theorem topWeight_factorization :
    (topWeightToDualZero p).comp (M.projectTopWeight (2 * d) (topWeight_bound p hp hN)) =
      p.pairWeight 0 :=
  p.pairWeight_factor (show 2 * d + 0 = -2 * -d by omega) (topWeight_bound p hp hN)

end Poincare

end StackMHS.MHS
