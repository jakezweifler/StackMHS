module

public import StackMHS.Hodge.ForgetSupport
public import Mathlib.RepresentationTheory.Invariants

/-!
# Finite group actions on singular cohomology

An action on a scheme acts on singular cohomology by pullback along the
inverse. The invariants form a rational mixed Hodge substructure because
the rational averaging projector is a morphism of mixed Hodge structures.
We use mathlib's representations, invariant submodules and averaging map.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS

section Average

variable {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module ℚ V]
  (ρ : Representation ℚ G V)

/-- Mathlib's averaging projector, with the rational denominator discharged. -/
def rationalAverage : Module.End ℚ V :=
  letI := Fintype.ofFinite G
  letI : Invertible (Fintype.card G : ℚ) := invertibleOfNonzero (by positivity)
  ρ.averageMap

theorem rationalAverage_eq [t : Fintype G] :
    rationalAverage ρ = (Fintype.card G : ℚ)⁻¹ • ∑ g, ρ g := by
  have h := Subsingleton.elim t (Fintype.ofFinite G)
  subst t
  simp [rationalAverage, Representation.averageMap, GroupAlgebra.average, map_sum, invOf_eq_inv]

theorem rationalAverage_apply [Fintype G] (x : V) :
    rationalAverage ρ x = (Fintype.card G : ℚ)⁻¹ • ∑ g, ρ g x := by
  rw [rationalAverage_eq, LinearMap.smul_apply, LinearMap.sum_apply]

theorem rationalAverage_mem (x : V) : rationalAverage ρ x ∈ ρ.invariants := by
  let := Fintype.ofFinite G
  let : Invertible (Fintype.card G : ℚ) := invertibleOfNonzero (by positivity)
  exact ρ.averageMap_invariant x

theorem rationalAverage_fixed (x : V) (hx : x ∈ ρ.invariants) : rationalAverage ρ x = x := by
  let := Fintype.ofFinite G
  let : Invertible (Fintype.card G : ℚ) := invertibleOfNonzero (by positivity)
  exact ρ.averageMap_id x hx

theorem rationalAverage_range : LinearMap.range (rationalAverage ρ) = ρ.invariants := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact rationalAverage_mem ρ y
  · intro h
    exact ⟨x, rationalAverage_fixed ρ x h⟩

variable [FiniteDimensional ℚ V] (M : MHS V) (a : G → M.Hom M)
  (ha : ∀ g, (a g).toLinearMap = ρ g)

/-- The rational average of Hodge morphisms is itself a Hodge morphism. -/
def MHS.invariantProjector : M.Hom M :=
  letI := Fintype.ofFinite G
  (Fintype.card G : ℚ)⁻¹ • ∑ g, a g

include ha in
theorem MHS.invariantProjector_toLinearMap :
    (M.invariantProjector a).toLinearMap = rationalAverage ρ := by
  let := Fintype.ofFinite G
  rw [rationalAverage_eq]
  change MHS.Hom.toLinearMapₗ ((Fintype.card G : ℚ)⁻¹ • ∑ g, a g) = _
  rw [map_smul, map_sum]
  exact congrArg ((Fintype.card G : ℚ)⁻¹ • ·) (Finset.sum_congr rfl fun i _ => ha i)

include ha in
theorem MHS.isSub_invariants : M.IsSub ρ.invariants := by
  rw [← rationalAverage_range, ← M.invariantProjector_toLinearMap ρ a ha]
  exact (M.invariantProjector a).isSub_range

end Average

namespace Betti

open scoped StackMHS.Betti

variable {K G : Type} [Field K] [Geo.Mixed] [Group G] (s : K →+* ℂ) (i : ℤ)
  {U : SchFT K} (a : G →* CategoryTheory.End U)

/-- Left action on rational singular cohomology by inverse pullback. -/
def singularAction : Representation ℚ G (cohom ℚ (U.pt (Sp.pt s)) i) where
  toFun g := (singularPull s i (a g⁻¹).asHom).toLinearMap
  map_one' := by rw [inv_one, map_one, CategoryTheory.End.one_asHom, singularPull_id]; rfl
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, CategoryTheory.End.mul_asHom, singularPull_comp]
    rfl

@[simp] theorem singularAction_apply (g : G) :
    singularAction s i a g = (singularPull s i (a g⁻¹).asHom).toLinearMap := rfl

theorem singularAction_mem (x : cohom ℚ (U.pt (Sp.pt s)) i) :
    x ∈ (singularAction s i a).invariants ↔ ∀ g : G, singularPull s i (a g).asHom x = x := by
  rw [Representation.mem_invariants]
  exact ⟨fun h g => by simpa only [singularAction_apply, inv_inv] using h g⁻¹,
    fun h g => h g⁻¹⟩

variable [Finite G]

/-- The invariant part of the actual singular cohomology is a sub-MHS. -/
theorem singularAction_isSub : (singularMHS s i U).IsSub (singularAction s i a).invariants :=
  (singularMHS s i U).isSub_invariants (singularAction s i a)
    (fun g => singularPull s i (a g⁻¹).asHom) (fun _ => rfl)

/-- The rational mixed Hodge structure on invariant singular cohomology. -/
abbrev singularInvariants : MHS (singularAction s i a).invariants :=
  (singularAction_isSub s i a).sub

end Betti

end StackMHS
