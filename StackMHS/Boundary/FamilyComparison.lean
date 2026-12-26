module

public import StackMHS.Boundary.CechAugmented
public import StackMHS.Boundary.Compactified

/-!
# The compactly supported boundary comparison for a finite closed cover

Fix a smooth quasi-projective compactification and a finite closed cover
of the reduced boundary with smooth nonempty-index intersections. The
augmented complex of signed coinvariants on components computes W₀ of
compactly supported cohomology, defined via proper pairs.

A perfect Tate pairing in mixed Hodge structures gives the surjection
from ordinary singular cohomology, its kernel and its factorization
through the top weight. Constructing that pairing geometrically is a
separate problem. The ambient indexing includes disconnected schemes.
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

local instance (k : ι) : IsQuasiProjective (D.piece k).π := by
  have : IsQuasiProjective A.boundary.π :=
    IsQuasiProjective.comp_isImmersion A.inclusion.hom A.ambient.π
  rw [← (D.inc k).over]
  exact IsQuasiProjective.comp_isImmersion (D.inc k).hom A.boundary.π

/-- The reduced signed complex of the closed cover computes W₀ of H_c. -/
def compactWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (D.branches (Sp.pt s) A.inclusion).chains k hk ≃ₗ[ℚ]
      (supports s A (k + 1)).str.W 0 :=
  (D.reducedWeightZeroEquiv s A.inclusion sm k hk).trans (weightEquiv s A (k + 1) 0).symm

@[simp] theorem compactWeightZeroEquiv_vertex (x : H0 (Sp.pt s) A.boundary) :
    (weightEquiv s A (0 + 1) 0
      (D.compactWeightZeroEquiv s A sm 0 (by decide)
        (D.reducedVertex (Sp.pt s) A.inclusion x))).val =
        δH ℚ (A.inclusion.an (Sp.pt s)) (show (0 : ℤ) + 1 = 1 by rfl) x := by
  rw [compactWeightZeroEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact D.reducedWeightZeroEquiv_vertex s A.inclusion sm x

local instance (n : ℕ) : FiniteDimensional ℚ ((D.branches (Sp.pt s) A.inclusion).chains.X n) :=
  D.finite_chains (Sp.pt s) A.inclusion n

variable (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- The natural comparison determined by the supplied pairing. -/
def comparison :
    cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (D.branches (Sp.pt s) A.inclusion).chains k hk :=
  Boundary.comparison _ (ordinary s U) (supports s A) d k hk p
    (D.compactWeightZeroEquiv s A sm k hk)

theorem comparison_eval (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology (D.branches (Sp.pt s) A.inclusion).chains k hk) :
    homologyToDual (D.branches (Sp.pt s) A.inclusion).chains (augmentedDegree k hk)
      (D.comparison s A sm d k hk p x) z =
      p (x ⊗ₜ[ℚ] (D.compactWeightZeroEquiv s A sm k hk z : supports s A (k + 1))) :=
  Boundary.comparison_eval _ (ordinary s U) (supports s A) d k hk p
    (D.compactWeightZeroEquiv s A sm k hk) x z

include hp in
theorem comparison_surjective : Function.Surjective (D.comparison s A sm d k hk p) :=
  Boundary.comparison_surjective _ (ordinary s U) (supports s A) d k hk p
    (D.compactWeightZeroEquiv s A sm k hk) hp

include hp in
theorem comparison_ker :
    LinearMap.ker (D.comparison s A sm d k hk p) =
      (singularMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ) - 1) :=
  Boundary.comparison_ker _ (ordinary s U) (supports s A) d k hk p
    (D.compactWeightZeroEquiv s A sm k hk) hp

/-- Reduced homology recovers the top weight quotient in every degree. -/
def topWeightEquiv :
    Filtered.Graded (singularMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (D.branches (Sp.pt s) A.inclusion).chains k hk :=
  topWeightBoundaryEquiv _ (ordinary s U) (supports s A) d k hk p
    (D.compactWeightZeroEquiv s A sm k hk) hp (nonnegative s A _ _ (by decide))

theorem comparison_factorization :
    (D.topWeightEquiv s A sm d k hk p hp).toLinearMap.comp
      ((singularMHS s (2 * (d : ℤ) - k - 1) U).projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound p hp (nonnegative s A _ _ (by decide)))).toLinearMap =
      D.comparison s A sm d k hk p :=
  Boundary.comparison_factorization _ (ordinary s U) (supports s A) d k hk p
    (D.compactWeightZeroEquiv s A sm k hk) hp (nonnegative s A _ _ (by decide))

end StackMHS.Boundary.ClosedFamily
