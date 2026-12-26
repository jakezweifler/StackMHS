module

public import StackMHS.Boundary.PairComponents
public import StackMHS.Hodge.CompactSupport
public import StackMHS.Geometry.Proj.BaseChange

/-!
# The compactly supported boundary comparison with smooth boundary

We use the cohomology of a proper compactified pair as the definition of
cohomology with compact supports. The natural isomorphism from that model
to any chosen compactified pair transports the computation of weight zero
and the comparison map. A comparison with a cochain construction using
topological supports is a separate question.

In the smooth case the only additional duality input for the surjection is
a perfect pairing of the actual ordinary and compactly supported groups in
the category of rational mixed Hodge structures.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.Compactified

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U)

/-- The chosen compactification supplies the existence instance for
the canonical compact-support model. -/
abbrev supports (i : ℤ) : MHSCat.{0} :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  compactSupport s i U

/-- The canonical model compared with the particular compactification A. -/
def supportIso (i : ℤ) : supports s A i ≅ A.supported s i :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  compactSupportIso s i U A

/-- Transport the actual underlying rational weight steps to a compactified pair. -/
def weightEquiv (i w : ℤ) :
    (supports s A i).str.W w ≃ₗ[ℚ] (relativeMHS s i A.inclusion).W w :=
  (MHSCat.forget.mapIso ((MHSCat.weight w).mapIso (supportIso s A i))).toLinearEquiv

theorem nonnegative (i w : ℤ) (hw : w < 0) : (supports s A i).str.W w = ⊥ :=
  (MHSCat.isZero_weight_iff _ _).mp
    (((MHSCat.isZero_weight_iff (A.supported s i) w).mpr
      (SmoothPair.nonnegative s A.inclusion i w hw)).of_iso
        ((MHSCat.weight w).mapIso (supportIso s A i)))

/-- The ordinary cohomology is that of U, independently of the compactification. -/
abbrev ordinary (U : SchFT K) (i : ℤ) := MHSCat.of (singularMHS s i U)

/-- Only the boundary components and the augmentation occur when the entire
boundary is smooth. -/
abbrev branches := SmoothPair.branches s A.inclusion

section Smooth

variable [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π]
  [Smooth A.boundary.π]

/-- The shifted comparison for compactly supported cohomology. -/
def weightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (branches s A).chains k hk ≃ₗ[ℚ] (supports s A (k + 1)).str.W 0 :=
  have : IsQuasiProjective A.boundary.π :=
    IsQuasiProjective.comp_isImmersion A.inclusion.hom A.ambient.π
  (SmoothPair.reducedWeightZeroEquiv s A.inclusion k hk).trans
    (weightEquiv s A (k + 1) 0).symm

local instance (n : ℕ) : FiniteDimensional ℚ ((branches s A).chains.X n) :=
  SmoothPair.finite_chains s A.inclusion n

variable (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- The comparison from the actual cohomology of the open scheme. -/
def comparison :
    cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (branches s A).chains k hk :=
  Boundary.comparison _ (ordinary s U) (supports s A) d k hk p (weightZeroEquiv s A k hk)

theorem comparison_eval (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology (branches s A).chains k hk) :
    homologyToDual (branches s A).chains (augmentedDegree k hk) (comparison s A d k hk p x) z =
      p (x ⊗ₜ[ℚ] (weightZeroEquiv s A k hk z : supports s A (k + 1))) :=
  Boundary.comparison_eval _ (ordinary s U) (supports s A) d k hk p
    (weightZeroEquiv s A k hk) x z

include hp in
theorem comparison_surjective : Function.Surjective (comparison s A d k hk p) :=
  Boundary.comparison_surjective _ (ordinary s U) (supports s A) d k hk p
    (weightZeroEquiv s A k hk) hp

include hp in
theorem comparison_ker :
    LinearMap.ker (comparison s A d k hk p) =
      (singularMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ) - 1) :=
  Boundary.comparison_ker _ (ordinary s U) (supports s A) d k hk p
    (weightZeroEquiv s A k hk) hp

/-- The top graded piece for a smooth compactification with smooth boundary. -/
def topWeightEquiv :
    Filtered.Graded (singularMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (branches s A).chains k hk :=
  topWeightBoundaryEquiv _ (ordinary s U) (supports s A) d k hk p
    (weightZeroEquiv s A k hk) hp (nonnegative s A _ _ (by decide))

theorem comparison_factorization :
    (topWeightEquiv s A d k hk p hp).toLinearMap.comp
      ((singularMHS s (2 * (d : ℤ) - k - 1) U).projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound p hp (nonnegative s A _ _ (by decide)))).toLinearMap =
      comparison s A d k hk p :=
  Boundary.comparison_factorization _ (ordinary s U) (supports s A) d k hk p
    (weightZeroEquiv s A k hk) hp (nonnegative s A _ _ (by decide))

end Smooth

end StackMHS.Boundary.Compactified
