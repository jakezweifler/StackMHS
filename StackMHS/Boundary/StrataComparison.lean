module

public import StackMHS.Boundary.FamilyComparison
public import StackMHS.Boundary.Distinct

/-!
# Boundary comparison on distinct strata

For a finite closed cover of the reduced boundary of a smooth
quasi-projective compactification, assume that all intersections indexed
by nonempty subsets are smooth. The signed complex on path components of
the distinct intersections computes W₀ of cohomology with compact supports.
Consequently a perfect Tate pairing in mixed Hodge structures identifies
the top weight of ordinary cohomology with reduced homology of that
complex. All maps use the augmentation over the ambient components.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.ClosedFamily

open StackMHS.Betti
open scoped StackMHS.Betti
open Compactified (supports ordinary weightEquiv nonnegative)

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) {ι : Type} [Finite ι] (D : ClosedFamily A.boundary ι)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

/-- Weight zero as reduced cohomology of the actual intersection complex. -/
def strataWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (D.strata (Sp.pt s) A.inclusion).chains k hk ≃ₗ[ℚ]
      (supports s A (k + 1)).str.W 0 :=
  (HomologicalComplex.homologyMapIso (dualComplexIso (D.strataIso (Sp.pt s) A.inclusion)).symm
    (augmentedDegree k hk)).toLinearEquiv.trans (D.compactWeightZeroEquiv s A sm k hk)

/-- Pullback to the distinct intersections preserves the weight-zero class. -/
theorem strataWeightZeroEquiv_pull (k : ℤ) (hk : -1 ≤ k)
    (x : reducedCohomology (D.branches (Sp.pt s) A.inclusion).chains k hk) :
    D.strataWeightZeroEquiv s A sm k hk
      (HomologicalComplex.homologyMap (dualComplexMap (D.strataIso (Sp.pt s) A.inclusion).hom)
        (augmentedDegree k hk) x) =
      D.compactWeightZeroEquiv s A sm k hk x := by
  let e := HomologicalComplex.homologyMapIso (dualComplexIso (D.strataIso (Sp.pt s) A.inclusion))
    (augmentedDegree k hk)
  exact congrArg (D.compactWeightZeroEquiv s A sm k hk) (e.toLinearEquiv.symm_apply_apply x)

include sm in
/-- The W₀ part of compactly supported cohomology vanishes in degrees
above the number of pieces of the closed cover. -/
theorem higher_compact_weight_zero (n : ℕ) (hn : Nat.card ι < n) :
    (supports s A n).str.W 0 = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨a, ha⟩ := (weightEquiv s A n 0).symm.surjective ⟨x, hx⟩
  have : IsQuasiProjective A.boundary.π :=
    IsQuasiProjective.comp_isImmersion A.inclusion.hom A.ambient.π
  have : ∀ k, IsQuasiProjective (D.piece k).π := by
    intro k
    rw [← (D.inc k).over]
    exact IsQuasiProjective.comp_isImmersion (D.inc k).hom A.boundary.π
  obtain ⟨z, rfl⟩ := (D.relativeEquiv s A.inclusion sm n).surjective a
  rw [D.higher_cohomology_zero (Sp.pt s) A.inclusion hn z, map_zero, map_zero] at ha
  rw [Submodule.mem_bot]
  exact congrArg Subtype.val ha.symm

local instance (n : ℕ) : FiniteDimensional ℚ ((D.strata (Sp.pt s) A.inclusion).chains.X n) :=
  D.finite_strata_chains (Sp.pt s) A.inclusion n
variable (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- The natural comparison determined by the supplied pairing. -/
def strataComparison :
    cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (D.strata (Sp.pt s) A.inclusion).chains k hk :=
  Boundary.comparison _ (ordinary s U) (supports s A) d k hk p
    (D.strataWeightZeroEquiv s A sm k hk)

theorem strataComparison_eval (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology (D.strata (Sp.pt s) A.inclusion).chains k hk) :
    homologyToDual (D.strata (Sp.pt s) A.inclusion).chains (augmentedDegree k hk)
      (D.strataComparison s A sm d k hk p x) z =
      p (x ⊗ₜ[ℚ] (D.strataWeightZeroEquiv s A sm k hk z : supports s A (k + 1))) :=
  Boundary.comparison_eval _ (ordinary s U) (supports s A) d k hk p
    (D.strataWeightZeroEquiv s A sm k hk) x z

include hp in
theorem strataComparison_surjective : Function.Surjective (D.strataComparison s A sm d k hk p) :=
  Boundary.comparison_surjective _ (ordinary s U) (supports s A) d k hk p
    (D.strataWeightZeroEquiv s A sm k hk) hp

include hp in
theorem strataComparison_ker :
    LinearMap.ker (D.strataComparison s A sm d k hk p) =
      (singularMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ) - 1) :=
  Boundary.comparison_ker _ (ordinary s U) (supports s A) d k hk p
    (D.strataWeightZeroEquiv s A sm k hk) hp

/-- Reduced homology recovers the top weight quotient in every degree. -/
def strataTopWeightEquiv :
    Filtered.Graded (singularMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (D.strata (Sp.pt s) A.inclusion).chains k hk :=
  topWeightBoundaryEquiv _ (ordinary s U) (supports s A) d k hk p
    (D.strataWeightZeroEquiv s A sm k hk) hp (nonnegative s A _ _ (by decide))

theorem strataComparison_factorization :
    (D.strataTopWeightEquiv s A sm d k hk p hp).toLinearMap.comp
      ((singularMHS s (2 * (d : ℤ) - k - 1) U).projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound p hp (nonnegative s A _ _ (by decide)))).toLinearMap =
      D.strataComparison s A sm d k hk p :=
  Boundary.comparison_factorization _ (ordinary s U) (supports s A) d k hk p
    (D.strataWeightZeroEquiv s A sm k hk) hp (nonnegative s A _ _ (by decide))

/-- The same comparison is obtained by putting the repeated tuples back in. -/
theorem strataComparison_include (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1)) :
    HomologicalComplex.homologyMap (D.strataIso (Sp.pt s) A.inclusion).hom
      (augmentedDegree k hk) (D.strataComparison s A sm d k hk p x) =
      D.comparison s A sm d k hk p x := by
  let L := (D.branches (Sp.pt s) A.inclusion).chains
  let n := augmentedDegree k hk
  have : FiniteDimensional ℚ (L.X n) := D.finite_chains (Sp.pt s) A.inclusion n
  apply (homologyDualEquiv L n).injective
  apply LinearMap.ext
  intro z
  change homologyToDual _ _ (HomologicalComplex.homologyMap
    (D.strataIso (Sp.pt s) A.inclusion).hom (augmentedDegree k hk)
    (D.strataComparison s A sm d k hk p x)) z =
    homologyToDual _ _ (D.comparison s A sm d k hk p x) z
  rw [homologyToDual_natural_apply, D.strataComparison_eval,
    D.strataWeightZeroEquiv_pull, D.comparison_eval]

end StackMHS.Boundary.ClosedFamily
