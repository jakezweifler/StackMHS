module

public import StackMHS.Boundary.UnionGraph
public import StackMHS.Boundary.Compactified

/-!
# Compactly supported boundary comparison for two closed strata

Let U admit a smooth quasi-projective compactification whose reduced
boundary is covered by two smooth closed subschemes with smooth overlap.
For the associated augmented graph of path components we identify reduced
cohomology with the weight-zero part of compactly supported cohomology of U.
We use compactly supported cohomology defined by proper pairs.

Given a perfect duality pairing in mixed Hodge structures, the resulting
map from ordinary singular cohomology of U onto reduced graph homology
has kernel the penultimate weight step. No weight spectral sequence
or topological comparison for supports is assumed.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.BinaryClosedCover

open StackMHS.Betti
open scoped StackMHS.Betti
open Compactified (supports ordinary weightEquiv nonnegative)

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) (C : BinaryClosedCover A.boundary)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π]
  [Smooth C.left.π] [Smooth C.right.π] [Smooth C.overlap.π]

/-- Compact support is transported to the compactification carrying the two strata. -/
def compactWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (C.branches s A.inclusion).chains k hk ≃ₗ[ℚ]
      (supports s A (k + 1)).str.W 0 :=
  have : IsQuasiProjective A.boundary.π :=
    IsQuasiProjective.comp_isImmersion A.inclusion.hom A.ambient.π
  (C.reducedWeightZeroEquiv s A.inclusion k hk).trans (weightEquiv s A (k + 1) 0).symm

@[simp] theorem compactWeightZeroEquiv_vertex (x : H0 s A.boundary) :
    (weightEquiv s A (0 + 1) 0
      (C.compactWeightZeroEquiv s A 0 (by decide) (C.reducedVertex s A.inclusion x))).val =
        δH ℚ (A.inclusion.an (Sp.pt s)) (show (0 : ℤ) + 1 = 1 by rfl) x := by
  have : IsQuasiProjective A.boundary.π :=
    IsQuasiProjective.comp_isImmersion A.inclusion.hom A.ambient.π
  rw [compactWeightZeroEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact C.reducedWeightZeroEquiv_vertex s A.inclusion x

@[simp] theorem compactWeightZeroEquiv_edge (x : H0 s C.overlap) :
    (weightEquiv s A (1 + 1) 0
      (C.compactWeightZeroEquiv s A 1 (by decide) (C.reducedEdge s A.inclusion x))).val =
        δH ℚ (A.inclusion.an (Sp.pt s)) (show (1 : ℤ) + 1 = 2 by rfl) (C.connecting s 0 rfl x) := by
  have : IsQuasiProjective A.boundary.π :=
    IsQuasiProjective.comp_isImmersion A.inclusion.hom A.ambient.π
  rw [compactWeightZeroEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact C.reducedWeightZeroEquiv_edge s A.inclusion x

local instance (n : ℕ) : FiniteDimensional ℚ ((C.branches s A.inclusion).chains.X n) :=
  C.finite_chains s A.inclusion n

variable (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- The natural comparison determined by the supplied pairing. -/
def comparison :
    cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (C.branches s A.inclusion).chains k hk :=
  Boundary.comparison _ (ordinary s U) (supports s A) d k hk p
    (C.compactWeightZeroEquiv s A k hk)

theorem comparison_eval (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology (C.branches s A.inclusion).chains k hk) :
    homologyToDual (C.branches s A.inclusion).chains (augmentedDegree k hk)
      (C.comparison s A d k hk p x) z =
      p (x ⊗ₜ[ℚ] (C.compactWeightZeroEquiv s A k hk z : supports s A (k + 1))) :=
  Boundary.comparison_eval _ (ordinary s U) (supports s A) d k hk p
    (C.compactWeightZeroEquiv s A k hk) x z

include hp in
theorem comparison_surjective : Function.Surjective (C.comparison s A d k hk p) :=
  Boundary.comparison_surjective _ (ordinary s U) (supports s A) d k hk p
    (C.compactWeightZeroEquiv s A k hk) hp

include hp in
theorem comparison_ker :
    LinearMap.ker (C.comparison s A d k hk p) =
      (singularMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ) - 1) :=
  Boundary.comparison_ker _ (ordinary s U) (supports s A) d k hk p
    (C.compactWeightZeroEquiv s A k hk) hp

/-- Reduced homology recovers the top weight quotient in every degree. -/
def topWeightEquiv :
    Filtered.Graded (singularMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (C.branches s A.inclusion).chains k hk :=
  topWeightBoundaryEquiv _ (ordinary s U) (supports s A) d k hk p
    (C.compactWeightZeroEquiv s A k hk) hp (nonnegative s A _ _ (by decide))

theorem comparison_factorization :
    (C.topWeightEquiv s A d k hk p hp).toLinearMap.comp
      ((singularMHS s (2 * (d : ℤ) - k - 1) U).projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound p hp (nonnegative s A _ _ (by decide)))).toLinearMap =
      C.comparison s A d k hk p :=
  Boundary.comparison_factorization _ (ordinary s U) (supports s A) d k hk p
    (C.compactWeightZeroEquiv s A k hk) hp (nonnegative s A _ _ (by decide))

end StackMHS.Boundary.BinaryClosedCover
