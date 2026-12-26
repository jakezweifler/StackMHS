module

public import StackMHS.Boundary.OrbitCells
public import StackMHS.Boundary.FiniteQuotient

/-!
# Weight-zero comparison for the finite orbit boundary complex

The target is the reduced homology of a symmetric Δ-complex of actual
group orbits of ordered strata. A finite group acts on a smooth
quasi-projective compactification and permutes the closed pieces of its
boundary cover. We assume that the scheme-theoretic intersections of
nonempty subsets of the pieces are smooth.

The source is invariant singular cohomology. The duality input is an
equivariant perfect Tate pairing on the original scheme. Weight zero
itself is computed independently of any pairing.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Boundary.ClosedFamily.LabelAction

open Compactified (supports fixedSupports fixedOrdinary fixedPairing fixedPairing_perfect
  EquivariantPairing fixed_nonnegative)

variable {G K : Type} [Group G] [Finite G] [Field K] [Geo.Mixed] (s : K →+* ℂ)
  {U : SchFT K} (A : Compactification U) (a : G →* CategoryTheory.End U)
  {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
  (b : LabelAction D A.inclusion G)
  (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

/-- The weight-zero part of invariant H_c in degree k + 1 is
computed from signed cochains of the orbit complex in reduced degree k. -/
def orbitWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (b.orbitComplex (Sp.pt s)).chains k hk ≃ₗ[ℚ]
      (fixedSupports s A a (k + 1)).str.W 0 :=
  (homologyMapIso (dualComplexIso (b.orbitIso (Sp.pt s))) (augmentedDegree k hk)).toLinearEquiv.trans
    (b.quotientWeightZeroEquiv s A a e sm k hk)

/-- An orbit cohomology class is compared by pulling back along the
actual projection of symmetric Δ-complexes. -/
theorem orbitWeightZeroEquiv_apply (k : ℤ) (hk : -1 ≤ k)
    (x : reducedCohomology (b.orbitComplex (Sp.pt s)).chains k hk) :
    (b.orbitWeightZeroEquiv s A a e sm k hk x).val.val =
      (D.strataWeightZeroEquiv s A sm k hk
        (homologyMap (dualComplexMap (b.action (Sp.pt s)).projection.chainsMap)
          (augmentedDegree k hk) x)).val := by
  change (b.quotientWeightZeroEquiv s A a e sm k hk (homologyMap
    (dualComplexMap (b.orbitIso (Sp.pt s)).hom) (augmentedDegree k hk) x)).val.val = _
  rw [b.quotientWeightZeroEquiv_apply, ← ModuleCat.comp_apply, ← homologyMap_comp,
    ← dualComplexMap_comp, b.projection_orbitIso]

variable (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (he : EquivariantPairing s A a d k p)
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

local instance (n : ℕ) : FiniteDimensional ℚ ((b.orbitComplex (Sp.pt s)).chains.X n) :=
  b.finite_orbit_chains (Sp.pt s) n

/-- From invariant singular classes to the reduced homology of the signed quotient. -/
def orbitComparison :
    (singularAction s (2 * (d : ℤ) - k - 1) a).invariants →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  Boundary.comparison _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.orbitWeightZeroEquiv s A a e sm k hk)

theorem orbitComparison_eval (x : (singularAction s (2 * (d : ℤ) - k - 1) a).invariants)
    (y : reducedCohomology (b.orbitComplex (Sp.pt s)).chains k hk) :
    homologyToDual (b.orbitComplex (Sp.pt s)).chains (augmentedDegree k hk)
      (b.orbitComparison s A a e sm d k hk p x) y =
      p (x.val ⊗ₜ[ℚ] (b.orbitWeightZeroEquiv s A a e sm k hk y).val.val) :=
  Boundary.comparison_eval _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.orbitWeightZeroEquiv s A a e sm k hk) x y

/-- On an invariant class, take the ordinary boundary comparison then
project the resulting homology class to the group quotient. -/
theorem orbitComparison_projection (x : (singularAction s (2 * (d : ℤ) - k - 1) a).invariants) :
    homologyMap (b.action (Sp.pt s)).projection.chainsMap (augmentedDegree k hk)
      (D.strataComparison s A sm d k hk p x.val) =
    b.orbitComparison s A a e sm d k hk p x := by
  let L := (b.orbitComplex (Sp.pt s)).chains
  let n := augmentedDegree k hk
  apply (homologyDualEquiv L n).injective
  apply LinearMap.ext
  intro z
  change homologyToDual _ _ (homologyMap (b.action (Sp.pt s)).projection.chainsMap
      (augmentedDegree k hk) (D.strataComparison s A sm d k hk p x.val)) z =
      homologyToDual _ _ (b.orbitComparison s A a e sm d k hk p x) z
  rw [homologyToDual_natural_apply, D.strataComparison_eval, b.orbitComparison_eval,
    b.orbitWeightZeroEquiv_apply]

include he hp in
/-- Equivariant perfect duality gives surjectivity onto the signed quotient homology. -/
theorem orbitComparison_surjective :
    Function.Surjective (b.orbitComparison s A a e sm d k hk p) :=
  Boundary.comparison_surjective _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.orbitWeightZeroEquiv s A a e sm k hk)
    (fixedPairing_perfect s A a d k p he hp)

include he hp in
/-- The kernel is the penultimate weight on the invariant cohomology. -/
theorem orbitComparison_ker :
    LinearMap.ker (b.orbitComparison s A a e sm d k hk p) =
      (singularInvariants s (2 * (d : ℤ) - k - 1) a).W (2 * (d : ℤ) - 1) :=
  Boundary.comparison_ker _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.orbitWeightZeroEquiv s A a e sm k hk)
    (fixedPairing_perfect s A a d k p he hp)

/-- The exact top weight of invariant cohomology. -/
def orbitTopWeightEquiv :
    Filtered.Graded (singularInvariants s (2 * (d : ℤ) - k - 1) a).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  topWeightBoundaryEquiv _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.orbitWeightZeroEquiv s A a e sm k hk)
    (fixedPairing_perfect s A a d k p he hp) (fixed_nonnegative s A a _ _ (by decide))

theorem orbitComparison_factorization :
    (b.orbitTopWeightEquiv s A a e sm d k hk p he hp).toLinearMap.comp
      ((singularInvariants s (2 * (d : ℤ) - k - 1) a).projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound (fixedPairing s A a d k p)
          (fixedPairing_perfect s A a d k p he hp)
          (fixed_nonnegative s A a _ _ (by decide)))).toLinearMap =
      b.orbitComparison s A a e sm d k hk p :=
  Boundary.comparison_factorization _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.orbitWeightZeroEquiv s A a e sm k hk)
    (fixedPairing_perfect s A a d k p he hp) (fixed_nonnegative s A a _ _ (by decide))

end StackMHS.Boundary.ClosedFamily.LabelAction
