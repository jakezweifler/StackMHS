module

public import StackMHS.Hodge.Duality
public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Tate-valued pairings and complementary weights

A pairing into ℚ(m) gives a morphism to the dual twisted by m. For a perfect
pairing strictness identifies each weight step with the annihilator of the
corresponding complementary step. Restriction onto the dual of any rational
weight space is surjective.

For Poincaré duality the intended pairing is into ℚ(−d), of weight 2d.
The existence, perfection and compatibility with both filtrations of a geometric
trace pairing are separate inputs. This file proves the algebraic implications.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module

namespace StackMHS

/-- Restricting a perfect pairing along an injection in its second argument
surjects onto the dual. No mixed Hodge structures are needed for this step. -/
theorem surjective_restrict_of_perfect {K U V Z : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup Z] [Module K Z] {p : U →ₗ[K] V →ₗ[K] K}
    (hp : p.IsPerfPair) (i : Z →ₗ[K] V) (hi : Function.Injective i) :
    Function.Surjective (i.dualMap.comp p) :=
  (LinearMap.dualMap_surjective_of_injective hi).comp hp.bijective_left.surjective

namespace MHS

variable {U V Z : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  [AddCommGroup Z] [Module ℚ Z] [FiniteDimensional ℚ Z]
  {M : MHS U} {N : MHS V} {P : MHS Z} {m : ℤ}

/-- The evaluation pairing is perfect on each rational mixed Hodge structure. -/
theorem isPerfPair_evaluation (M : MHS U) :
    (TensorProduct.curry M.evaluation.toLinearMap).IsPerfPair :=
  LinearMap.IsPerfPair.id

namespace Hom

variable (p : Hom (M.tensor N) (tate m))

/-- A Tate-valued pairing vanishes below the weight of its target. -/
theorem pairing_zero_of_weight_lt {i j : ℤ} (h : i + j < -2 * m)
    {x : U} {y : V} (hx : x ∈ M.W i) (hy : y ∈ N.W j) : p (x ⊗ₜ[ℚ] y) = 0 := by
  have hp := p.mapW _ ⟨_, tmul_mem_W hx hy, rfl⟩
  rwa [tate_W, ite_eq_right (not_le.mpr h), Submodule.mem_bot] at hp

/-- The analogous vanishing for Hodge levels above the target Hodge index. -/
theorem pairing_zero_of_hodge_gt {i j : ℤ} (h : -m < i + j)
    {x : ℂ ⊗[ℚ] U} {y : ℂ ⊗[ℚ] V} (hx : x ∈ M.F i) (hy : y ∈ N.F j) :
    p.toLinearMap.baseChange ℂ (tmulC U V x y) = 0 := by
  have hp := p.mapF _ ⟨_, tmulC_mem_F hx hy, rfl⟩
  rwa [tate_F, ite_eq_right (not_le.mpr h), Submodule.mem_bot] at hp

/-- Transpose a pairing into ℚ(m). The corresponding dual carries the same twist. -/
def curryTate : Hom M (N.dual.twist m) where
  toLinearMap := TensorProduct.curry p.toLinearMap
  mapW i := by
    rintro _ ⟨u, hu, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr fun v hv => ?_
    exact p.pairing_zero_of_weight_lt (by omega) hu hv
  mapF i := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_annihilatorℂ.mpr fun y hy => ?_
    rw [dualBaseChange_curry, p.pairing_zero_of_hodge_gt (by omega) hx hy, map_zero]

@[simp] theorem curryTate_toLinearMap :
    p.curryTate.toLinearMap = TensorProduct.curry p.toLinearMap := rfl

@[simp] theorem curryTate_apply (x : U) (y : V) :
    p.curryTate x y = p (x ⊗ₜ[ℚ] y) := rfl

/-- A morphism to a Tate-twisted dual defines a pairing into the Tate line. -/
def uncurryTate (f : Hom M (N.dual.twist m)) : Hom (M.tensor N) (tate m) :=
  ofTensor (TensorProduct.lift f.toLinearMap) (by
    intro i j x y hx hy
    rw [tate_W]
    split
    · exact Submodule.mem_top
    · have h := f.mapW _ ⟨x, hx, rfl⟩
      rw [twist_W, dual_W, Submodule.mem_dualAnnihilator] at h
      exact (Submodule.mem_bot _).mpr (h y (N.monoW (by omega) hy))) (by
    intro i j x y hx hy
    rw [tate_F]
    split
    · exact Submodule.mem_top
    · have h := f.mapF _ ⟨x, hx, rfl⟩
      rw [twist_F, dual_F, mem_annihilatorℂ] at h
      rw [Submodule.mem_bot, ← (TensorProduct.rid ℚ ℂ).injective.eq_iff, map_zero,
        ← dualBaseChange_curry, show TensorProduct.curry (TensorProduct.lift f.toLinearMap) =
          f.toLinearMap by rfl]
      exact h y (N.antiF (by omega) hy))

@[simp] theorem uncurryTate_apply (f : Hom M (N.dual.twist m)) (x : U) (y : V) :
    f.uncurryTate (x ⊗ₜ[ℚ] y) = f x y := rfl

@[simp] theorem uncurryTate_curryTate : p.curryTate.uncurryTate = p :=
  Hom.ext (TensorProduct.ext' fun _ _ => rfl)

@[simp] theorem curryTate_uncurryTate (f : Hom M (N.dual.twist m)) :
    f.uncurryTate.curryTate = f := Hom.ext rfl

end Hom

/-- Filtered Tate-valued pairings correspond to morphisms into the twisted dual. -/
def pairingTateEquiv (M : MHS U) (N : MHS V) (m : ℤ) :
    Hom (M.tensor N) (tate m) ≃ Hom M (N.dual.twist m) where
  toFun := Hom.curryTate
  invFun := Hom.uncurryTate
  left_inv := Hom.uncurryTate_curryTate
  right_inv := Hom.curryTate_uncurryTate

/-- The canonical perfect pairing between a twisted dual and the original
structure, with values in the Tate line of the same twist. -/
def twistedEvaluation (N : MHS V) (m : ℤ) :
    Hom ((N.dual.twist m).tensor N) (tate m) :=
  (Hom.id (N.dual.twist m)).uncurryTate

@[simp] theorem twistedEvaluation_apply (N : MHS V) (m : ℤ) (φ : Dual ℚ V) (x : V) :
    N.twistedEvaluation m (φ ⊗ₜ[ℚ] x) = φ x := rfl

theorem isPerfPair_twistedEvaluation (N : MHS V) (m : ℤ) :
    (TensorProduct.curry (N.twistedEvaluation m).toLinearMap).IsPerfPair :=
  LinearMap.IsPerfPair.id

namespace Hom

variable (p : Hom (M.tensor N) (tate m))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- A perfect Tate-valued pairing induces an isomorphism in mixed Hodge structures. -/
def curryTateInv : Hom (N.dual.twist m) M :=
  p.curryTate.inverse hp.bijective_left

@[simp] theorem curryTateInv_comp : (p.curryTateInv hp).comp p.curryTate = id M :=
  p.curryTate.inverse_comp _

@[simp] theorem curryTate_comp : p.curryTate.comp (p.curryTateInv hp) = id (N.dual.twist m) :=
  p.curryTate.comp_inverse _

/-- Restriction of the pairing to a mixed Hodge subspace of the second factor. -/
def pairRestrict (i : Hom P N) : Hom M (P.dual.twist m) :=
  (i.dual.twist m).comp p.curryTate

@[simp] theorem pairRestrict_apply (i : Hom P N) (x : U) (z : Z) :
    p.pairRestrict i x z = p (x ⊗ₜ[ℚ] i z) := rfl

/-- Restriction of the second argument to a rational weight subspace. -/
def pairWeight (j : ℤ) : Hom M ((N.isSub_W j).sub.dual.twist m) :=
  p.pairRestrict (N.isSub_W j).inclusion

@[simp] theorem pairWeight_apply (j : ℤ) (x : U) (y : N.W j) :
    p.pairWeight j x y = p (x ⊗ₜ[ℚ] (y : V)) := rfl

include hp

theorem pairRestrict_surjective (i : Hom P N) (hi : Function.Injective i.toLinearMap) :
    Function.Surjective (p.pairRestrict i).toLinearMap :=
  surjective_restrict_of_perfect hp i.toLinearMap hi

theorem pairWeight_surjective (j : ℤ) : Function.Surjective (p.pairWeight j).toLinearMap :=
  p.pairRestrict_surjective hp _ (N.W j).subtype_injective

/-- The weight steps complementary to the target weight minus one are
orthogonal complements. Strictness gives equality, including surjectivity
onto the annihilator. -/
theorem weight_pairing_eq {i j : ℤ} (hij : i + j = -2 * m - 1) :
    (M.W i).map p.curryTate.toLinearMap = (N.W j).dualAnnihilator := by
  have hs : Function.Surjective p.curryTate.toLinearMap := hp.bijective_left.surjective
  rw [p.curryTate.strictW, LinearMap.range_eq_top.mpr hs, top_inf_eq, twist_W,
    dual_W, show -1 - (i + 2 * m) = j by omega]

theorem mem_weight_iff_pairing_zero {i j : ℤ} (hij : i + j = -2 * m - 1) (x : U) :
    x ∈ M.W i ↔ ∀ y ∈ N.W j, p (x ⊗ₜ[ℚ] y) = 0 := by
  have hi : Function.Injective p.curryTate.toLinearMap := hp.bijective_left.injective
  change _ ↔ ∀ y ∈ N.W j, p.curryTate.toLinearMap x y = 0
  rw [← Submodule.mem_dualAnnihilator, ← p.weight_pairing_eq hp hij,
    ← Submodule.mem_comap, Submodule.comap_map_eq_of_injective hi]

/-- Either complementary bound is equivalent to the other. -/
theorem weight_top_iff {i j : ℤ} (hij : i + j = -2 * m) :
    M.W i = ⊤ ↔ N.W (j - 1) = ⊥ := by
  have hb : Function.Bijective p.curryTate.toLinearMap := hp.bijective_left
  rw [← (Submodule.map_injective_of_injective hb.injective).eq_iff,
    p.weight_pairing_eq hp (show i + (j - 1) = -2 * m - 1 by omega),
    Submodule.map_top, LinearMap.range_eq_top.mpr hb.surjective,
    Submodule.dualAnnihilator_eq_top_iff]

/-- The kernel of restriction to the jth weight is precisely the weight below
the complementary index. -/
theorem pairWeight_ker {i j : ℤ} (hij : i + j = -2 * m) :
    LinearMap.ker (p.pairWeight j).toLinearMap = M.W (i - 1) := by
  ext x
  rw [LinearMap.mem_ker, p.mem_weight_iff_pairing_zero hp
    (show i - 1 + j = -2 * m - 1 by omega)]
  constructor
  · intro h y hy
    exact DFunLike.congr_fun h (⟨y, hy⟩ : N.W j)
  · intro h
    exact LinearMap.ext fun y => h y y.property

/-- The restriction fits in an exact sequence even when neither weight is extremal. -/
theorem pairWeight_shortExact {i j : ℤ} (hij : i + j = -2 * m) :
    Function.Injective (M.W (i - 1)).subtype ∧
      Function.Exact (M.W (i - 1)).subtype (p.pairWeight j).toLinearMap ∧
      Function.Surjective (p.pairWeight j).toLinearMap := by
  refine ⟨(M.W (i - 1)).subtype_injective, ?_, p.pairWeight_surjective hp j⟩
  rw [LinearMap.exact_iff, Submodule.range_subtype, p.pairWeight_ker hp hij]

end Hom

/-- The weight-zero consequence of an MHS Poincaré pairing in dimension d.
The target here is the ordinary rational dual of W₀, forgetting the twist.
No bound on negative weights is needed. -/
theorem weightZero_shortExact {d : ℤ} (p : Hom (M.tensor N) (tate (-d)))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    Function.Injective (M.W (2 * d - 1)).subtype ∧
      Function.Exact (M.W (2 * d - 1)).subtype
        ((N.W 0).subtype.dualMap.comp (TensorProduct.curry p.toLinearMap)) ∧
      Function.Surjective ((N.W 0).subtype.dualMap.comp (TensorProduct.curry p.toLinearMap)) :=
  p.pairWeight_shortExact hp (show 2 * d + 0 = -2 * -d by omega)

theorem weightZero_surjective {d : ℤ} (p : Hom (M.tensor N) (tate (-d)))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    Function.Surjective ((N.W 0).subtype.dualMap.comp (TensorProduct.curry p.toLinearMap)) :=
  (weightZero_shortExact p hp).2.2

namespace Hom

variable (p : Hom (M.tensor N) (tate m))

/-- Interchange the two arguments of a Tate-valued pairing. -/
def flipPairing : Hom (N.tensor M) (tate m) :=
  p.comp (tensorComm N M)

@[simp] theorem flipPairing_apply (x : U) (y : V) :
    p.flipPairing (y ⊗ₜ[ℚ] x) = p (x ⊗ₜ[ℚ] y) := rfl

@[simp] theorem flipPairing_flipPairing : p.flipPairing.flipPairing = p :=
  Hom.ext (TensorProduct.ext' fun _ _ => rfl)

theorem isPerfPair_flipPairing (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    (TensorProduct.curry p.flipPairing.toLinearMap).IsPerfPair := hp.flip

variable {S : Submodule ℚ U} {T : Submodule ℚ V}
  (hS : M.IsSub S) (hT : N.IsSub T)
  (hL : ∀ x ∈ S, ∀ y, p (x ⊗ₜ[ℚ] y) = 0)
  (hR : ∀ x, ∀ y ∈ T, p (x ⊗ₜ[ℚ] y) = 0)

/-- Descend a filtered pairing to a quotient in the first argument. -/
def descPairingLeft : Hom (hS.quotient.tensor N) (tate m) :=
  (p.curryTate.descQuotient hS fun x hx => LinearMap.ext (hL x hx)).uncurryTate

@[simp] theorem descPairingLeft_apply (x : U) (y : V) :
    p.descPairingLeft hS hL (S.mkQ x ⊗ₜ[ℚ] y) = p (x ⊗ₜ[ℚ] y) := rfl

/-- Descend both arguments of a filtered pairing. -/
def descPairing : Hom (hS.quotient.tensor hT.quotient) (tate m) :=
  ((p.descPairingLeft hS hL).flipPairing.descPairingLeft hT (by
    intro y hy z
    obtain ⟨x, rfl⟩ := S.mkQ_surjective z
    exact hR x y hy)).flipPairing

@[simp] theorem descPairing_apply (x : U) (y : V) :
    p.descPairing hS hT hL hR (S.mkQ x ⊗ₜ[ℚ] T.mkQ y) = p (x ⊗ₜ[ℚ] y) := rfl

end Hom

end MHS
end StackMHS
