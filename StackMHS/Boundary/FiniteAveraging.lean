module

public import StackMHS.Hodge.SingularAction
public import StackMHS.Hodge.Pairing
public import Mathlib.RepresentationTheory.Coinvariants

/-!
# Averaging and perfect pairings on invariant subspaces

Over the rationals every coinvariant class of a finite group has a
canonical invariant representative. For a perfect equivariant pairing,
testing against invariant representatives suffices to detect invariant
vectors. This gives a perfect pairing on invariant mixed Hodge structures.
-/

@[expose] public noncomputable section

open Representation

namespace StackMHS

variable {G U V : Type*} [Group G] [Finite G]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  (ρ : Representation ℚ G U) (σ : Representation ℚ G V)

/-- The average does not change the class of a vector in the coinvariants. -/
theorem rationalAverage_mk (x : U) :
    Coinvariants.mk ρ (rationalAverage ρ x) = Coinvariants.mk ρ x := by
  let := Fintype.ofFinite G
  rw [rationalAverage_apply, map_smul, map_sum]
  simp only [Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℚ]
  exact inv_smul_smul₀ (by positivity) _

/-- Averaging is unchanged when applied to a translate. -/
theorem rationalAverage_orbit (g : G) (x : U) :
    rationalAverage ρ (ρ g x) = rationalAverage ρ x := by
  let := Fintype.ofFinite G
  rw [rationalAverage_apply, rationalAverage_apply]
  apply congrArg ((Fintype.card G : ℚ)⁻¹ • ·)
  rw [← Function.Bijective.sum_comp (Group.mulRight_bijective g) (fun i => ρ i x)]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_mul]; rfl)

/-- The canonical representative is an invariant vector. -/
def averageSection : ρ.Coinvariants →ₗ[ℚ] U :=
  Coinvariants.lift ρ (rationalAverage ρ) (fun g => LinearMap.ext (rationalAverage_orbit ρ g))

@[simp] theorem averageSection_mk (x : U) :
    averageSection ρ (Coinvariants.mk ρ x) = rationalAverage ρ x := rfl

@[simp] theorem mk_averageSection (x : ρ.Coinvariants) :
    Coinvariants.mk ρ (averageSection ρ x) = x := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective ρ x
  exact rationalAverage_mk ρ x

/-- Every equivariant linear map commutes with averaging. -/
theorem rationalAverage_natural (f : U →ₗ[ℚ] V) (h : ∀ g x, f (ρ g x) = σ g (f x)) (x : U) :
    f (rationalAverage ρ x) = rationalAverage σ (f x) := by
  let := Fintype.ofFinite G
  rw [rationalAverage_apply, rationalAverage_apply, map_smul, map_sum]
  simp only [h]

/-- An invariant functional evaluates a vector and its average identically. -/
theorem rationalAverage_eval (f : U →ₗ[ℚ] V) (h : ∀ g x, f (ρ g x) = f x) (x : U) :
    f (rationalAverage ρ x) = f x := by
  let := Fintype.ofFinite G
  rw [rationalAverage_apply, map_smul, map_sum]
  simp only [h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ]
  exact inv_smul_smul₀ (by positivity) _

namespace MHS.Hom

variable [FiniteDimensional ℚ U] [FiniteDimensional ℚ V] {M : MHS U} {N : MHS V}
  {m : ℤ} (p : Hom (M.tensor N) (tate m))
  (hρ : M.IsSub ρ.invariants) (hσ : N.IsSub σ.invariants)
  (he : ∀ g x y, p (ρ g x ⊗ₜ[ℚ] σ g y) = p (x ⊗ₜ[ℚ] y))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- Restrict a Tate-valued pairing to the two fixed substructures. -/
def invariantPairing : Hom (hρ.sub.tensor hσ.sub) (tate m) :=
  p.comp (hρ.inclusion.tensor hσ.inclusion)

omit [Finite G] in
@[simp] theorem invariantPairing_apply (x : ρ.invariants) (y : σ.invariants) :
    p.invariantPairing ρ σ hρ hσ (x ⊗ₜ[ℚ] y) = p (x.val ⊗ₜ[ℚ] y.val) := rfl

include he in
theorem pairing_average_right (x : ρ.invariants) (y : V) :
    p (x.val ⊗ₜ[ℚ] rationalAverage σ y) = p (x.val ⊗ₜ[ℚ] y) := by
  apply rationalAverage_eval σ (TensorProduct.curry p.toLinearMap x.val)
  intro g z
  have h := he g x.val z
  rw [x.property g] at h
  exact h

include he hp in
theorem invariantPairing_injective :
    Function.Injective (TensorProduct.curry (p.invariantPairing ρ σ hρ hσ).toLinearMap) := by
  intro x y h
  apply Subtype.ext
  apply hp.bijective_left.injective
  apply LinearMap.ext
  intro v
  change p (x.val ⊗ₜ[ℚ] v) = p (y.val ⊗ₜ[ℚ] v)
  rw [← p.pairing_average_right ρ σ he x, ← p.pairing_average_right ρ σ he y]
  exact DFunLike.congr_fun h ⟨_, rationalAverage_mem σ v⟩

include he hp in
/-- An equivariant perfect pairing is perfect on the fixed vectors. -/
theorem isPerfPair_invariantPairing :
    (TensorProduct.curry (p.invariantPairing ρ σ hρ hσ).toLinearMap).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_injective (p.invariantPairing_injective ρ σ hρ hσ he hp)
  exact p.flipPairing.invariantPairing_injective σ ρ hσ hρ
    (fun g y x => he g x y) (p.isPerfPair_flipPairing hp)

end MHS.Hom

end StackMHS
