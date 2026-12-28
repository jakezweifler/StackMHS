module

public import StackMHS.Boundary.OrbitComparison

/-!
# Rational duality and boundary homology

Transpose the weight-zero inclusion using a rational pairing. In the
finite quotient case the image of that inclusion consists of invariant
classes. Averaging any preimage therefore gives an invariant preimage.
Neither argument requires the pairing to preserve the Hodge filtrations.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Boundary

section Linear

variable {G U V : Type*} [Group G] [Finite G]
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  (ρ : Representation ℚ G U) (σ : Representation ℚ G V)
  (C : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i : ℕ) [FiniteDimensional ℚ (C.X i)]
  (p : U →ₗ[ℚ] V →ₗ[ℚ] ℚ) (j : (dualComplex C).homology i →ₗ[ℚ] V)

/-- When the dual classes are fixed by the group, averaging preserves
their pairing with every preimage of a homology class. -/
theorem mapOfPairing_invariants_surjective
    (he : ∀ g x y, p (ρ g x) (σ g y) = p x y) (hp : p.IsPerfPair)
    (hj : Function.Injective j) (fixed : ∀ g z, σ g (j z) = j z) :
    Function.Surjective ((mapOfPairing C i p j).comp ρ.invariants.subtype) := by
  have hinv : ∀ g x, mapOfPairing C i p j (ρ g x) = mapOfPairing C i p j x := by
    intro g x
    apply (homologyDualEquiv C i).injective
    apply LinearMap.ext
    intro z
    change homologyToDual C i _ z = homologyToDual C i _ z
    rw [mapOfPairing_eval, mapOfPairing_eval, ← he g x (j z), fixed]
  intro y
  obtain ⟨x, hx⟩ := mapOfPairing_surjective C i p j hp hj y
  exact ⟨⟨_, rationalAverage_mem ρ x⟩, (rationalAverage_eval ρ _ hinv x).trans hx⟩

end Linear

namespace ClosedFamily

open Compactified (supports supportAction fixedSupports)

section Scheme

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) {ι : Type} [Finite ι] (D : ClosedFamily A.boundary ι)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
  (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ] supports s A (k + 1) →ₗ[ℚ] ℚ)

local instance (n : ℕ) : FiniteDimensional ℚ ((D.strata (Sp.pt s) A.inclusion).chains.X n) :=
  D.finite_strata_chains (Sp.pt s) A.inclusion n

/-- Dualize the weight-zero inclusion for a compactification. -/
def rationalStrataComparison :
    cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (D.strata (Sp.pt s) A.inclusion).chains k hk :=
  mapOfPairing (D.strata (Sp.pt s) A.inclusion).chains (augmentedDegree k hk) p
    (((supports s A (k + 1)).str.W 0).subtype.comp
      (D.strataWeightZeroEquiv s A sm k hk).toLinearMap)

theorem rationalStrataComparison_eval (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology (D.strata (Sp.pt s) A.inclusion).chains k hk) :
    homologyToDual (D.strata (Sp.pt s) A.inclusion).chains (augmentedDegree k hk)
      (D.rationalStrataComparison s A sm d k hk p x) z =
      p x (D.strataWeightZeroEquiv s A sm k hk z).val :=
  mapOfPairing_eval _ _ p _ x z

theorem rationalStrataComparison_surjective (hp : p.IsPerfPair) :
    Function.Surjective (D.rationalStrataComparison s A sm d k hk p) :=
  mapOfPairing_surjective _ _ p _ hp (Subtype.val_injective.comp
    (D.strataWeightZeroEquiv s A sm k hk).injective)

/-- For a Tate-valued MHS pairing this recovers the filtered comparison. -/
theorem rationalStrataComparison_eq (q : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ)))) :
    D.rationalStrataComparison s A sm d k hk (TensorProduct.curry q.toLinearMap) =
      D.strataComparison s A sm d k hk q := by
  apply LinearMap.ext
  intro x
  apply (homologyDualEquiv (D.strata (Sp.pt s) A.inclusion).chains (augmentedDegree k hk)).injective
  apply LinearMap.ext
  intro z
  change homologyToDual _ _ _ z = homologyToDual _ _ _ z
  rw [rationalStrataComparison_eval, strataComparison_eval]
  rfl

end Scheme

namespace LabelAction

variable {G K : Type} [Group G] [Finite G] [Field K] [Geo.Mixed] (s : K →+* ℂ)
  {U : SchFT K} (A : Compactification U) (a : G →* CategoryTheory.End U)
  {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι} (b : LabelAction D A.inclusion G)
  (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
  (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ] supports s A (k + 1) →ₗ[ℚ] ℚ)

local instance (n : ℕ) : FiniteDimensional ℚ ((b.orbitComplex (Sp.pt s)).chains.X n) :=
  b.finite_orbit_chains (Sp.pt s) n

/-- Include the classes from signed orbit cohomology into scheme compact supports. -/
def orbitSupportInclusion :
    reducedCohomology (b.orbitComplex (Sp.pt s)).chains k hk →ₗ[ℚ] supports s A (k + 1) :=
  (supportAction s A a (k + 1)).invariants.subtype.comp
    (((fixedSupports s A a (k + 1)).str.W 0).subtype.comp
      (b.orbitWeightZeroEquiv s A a e sm k hk).toLinearMap)

/-- Transpose the signed orbit inclusion on invariant singular cohomology. -/
def rationalOrbitComparison :
    (singularAction s (2 * (d : ℤ) - k - 1) a).invariants →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  (mapOfPairing (b.orbitComplex (Sp.pt s)).chains (augmentedDegree k hk) p
    (b.orbitSupportInclusion s A a e sm k hk)).comp
      (singularAction s (2 * (d : ℤ) - k - 1) a).invariants.subtype

theorem rationalOrbitComparison_eval (x : (singularAction s (2 * (d : ℤ) - k - 1) a).invariants)
    (z : reducedCohomology (b.orbitComplex (Sp.pt s)).chains k hk) :
    homologyToDual (b.orbitComplex (Sp.pt s)).chains (augmentedDegree k hk)
      (b.rationalOrbitComparison s A a e sm d k hk p x) z =
      p x.val (b.orbitWeightZeroEquiv s A a e sm k hk z).val.val :=
  mapOfPairing_eval _ _ p (b.orbitSupportInclusion s A a e sm k hk) x.val z

/-- The comparison on invariant classes is the projection to orbit homology
of the rational comparison for the original cover. -/
theorem rationalOrbitComparison_projection
    (x : (singularAction s (2 * (d : ℤ) - k - 1) a).invariants) :
    homologyMap (b.action (Sp.pt s)).projection.chainsMap (augmentedDegree k hk)
      (D.rationalStrataComparison s A sm d k hk p x.val) =
    b.rationalOrbitComparison s A a e sm d k hk p x := by
  apply (homologyDualEquiv (b.orbitComplex (Sp.pt s)).chains (augmentedDegree k hk)).injective
  apply LinearMap.ext
  intro z
  change homologyToDual _ _ _ z = homologyToDual _ _ _ z
  rw [homologyToDual_natural_apply, D.rationalStrataComparison_eval,
    b.rationalOrbitComparison_eval, b.orbitWeightZeroEquiv_apply]

/-- The previous comparison for an MHS pairing has the same underlying map. -/
theorem rationalOrbitComparison_eq (q : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ)))) :
    b.rationalOrbitComparison s A a e sm d k hk (TensorProduct.curry q.toLinearMap) =
      b.orbitComparison s A a e sm d k hk q := by
  apply LinearMap.ext
  intro x
  rw [← b.rationalOrbitComparison_projection, D.rationalStrataComparison_eq,
    b.orbitComparison_projection]

theorem rationalOrbitComparison_surjective
    (he : ∀ g x y, p (singularAction s (2 * (d : ℤ) - k - 1) a g x)
      (supportAction s A a (k + 1) g y) = p x y) (hp : p.IsPerfPair) :
    Function.Surjective (b.rationalOrbitComparison s A a e sm d k hk p) :=
  mapOfPairing_invariants_surjective (singularAction s _ a) (supportAction s A a _)
    _ _ p (b.orbitSupportInclusion s A a e sm k hk) he hp
    (Subtype.val_injective.comp (Subtype.val_injective.comp
      (b.orbitWeightZeroEquiv s A a e sm k hk).injective))
    (fun g z => (b.orbitWeightZeroEquiv s A a e sm k hk z).val.property g)

end LabelAction

end ClosedFamily

end StackMHS.Boundary
