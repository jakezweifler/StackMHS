module

public import StackMHS.Boundary.Equivariant

/-!
# Boundary comparison for a finite quotient

We use the fixed substructures of ordinary and compactly supported scheme
cohomology and the signed chains of the intersection complex modulo the
group. Equivariant perfect duality on the scheme implies perfect duality
on fixed substructures. The comparison to quotient homology is the
ordinary comparison followed by projection to coinvariants.

Identifying those fixed substructures with an intrinsic stack cohomology
theory is separate. Here the compact-support model uses proper pairs.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Boundary

open Compactified (supports fixedSupports fixedOrdinary supportAction supportAction_isSub
  fixed_nonnegative)

variable {G K : Type} [Group G] [Finite G] [Field K] [Geo.Mixed] (s : K →+* ℂ)
  {U : SchFT K} (A : Compactification U) (a : G →* CategoryTheory.End U)

namespace Compactified

variable (d : ℕ) (k : ℤ)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))

/-- The two inverse pullbacks leave the Tate pairing unchanged. -/
def EquivariantPairing : Prop :=
  ∀ g x y, p ((singularAction s (2 * (d : ℤ) - k - 1) a g x) ⊗ₜ[ℚ]
    (supportAction s A a (k + 1) g y)) = p (x ⊗ₜ[ℚ] y)

/-- The restricted pairing of the invariant substructures. -/
def fixedPairing :
    MHS.Hom ((fixedOrdinary s a (2 * (d : ℤ) - k - 1)).str.tensor
      (fixedSupports s A a (k + 1)).str) (MHS.tate (-(d : ℤ))) :=
  p.invariantPairing _ _ (singularAction_isSub s _ a) (supportAction_isSub s A a _)

theorem fixedPairing_perfect (he : EquivariantPairing s A a d k p)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    (TensorProduct.curry (fixedPairing s A a d k p).toLinearMap).IsPerfPair :=
  p.isPerfPair_invariantPairing _ _ (singularAction_isSub s _ a) (supportAction_isSub s A a _) he hp

end Compactified

namespace ClosedFamily.LabelAction

open Compactified (fixedPairing fixedPairing_perfect EquivariantPairing)

variable {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
  (b : LabelAction D A.inclusion G)
  (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
  (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (he : EquivariantPairing s A a d k p)
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

local instance (n : ℕ) : FiniteDimensional ℚ ((b.quotientChains (Sp.pt s)).X n) :=
  b.finite_quotient (Sp.pt s) n

/-- From invariant singular classes to the reduced homology of the signed quotient. -/
def comparison :
    (singularAction s (2 * (d : ℤ) - k - 1) a).invariants →ₗ[ℚ]
      reducedHomology (b.quotientChains (Sp.pt s)) k hk :=
  Boundary.comparison _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.quotientWeightZeroEquiv s A a e sm k hk)

theorem comparison_eval (x : (singularAction s (2 * (d : ℤ) - k - 1) a).invariants)
    (y : reducedCohomology (b.quotientChains (Sp.pt s)) k hk) :
    homologyToDual (b.quotientChains (Sp.pt s)) (augmentedDegree k hk)
      (b.comparison s A a e sm d k hk p x) y =
      p (x.val ⊗ₜ[ℚ] (b.quotientWeightZeroEquiv s A a e sm k hk y).val.val) :=
  Boundary.comparison_eval _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.quotientWeightZeroEquiv s A a e sm k hk) x y

/-- On an invariant class, take the ordinary boundary comparison then
project the resulting homology class to the group quotient. -/
theorem comparison_projection (x : (singularAction s (2 * (d : ℤ) - k - 1) a).invariants) :
    homologyMap (GroupComplex.projection (b.onChains (Sp.pt s))) (augmentedDegree k hk)
      (D.strataComparison s A sm d k hk p x.val) =
    b.comparison s A a e sm d k hk p x := by
  let L := b.quotientChains (Sp.pt s)
  let n := augmentedDegree k hk
  apply (homologyDualEquiv L n).injective
  apply LinearMap.ext
  intro z
  change homologyToDual _ _ (homologyMap (GroupComplex.projection (b.onChains (Sp.pt s)))
      (augmentedDegree k hk) (D.strataComparison s A sm d k hk p x.val)) z =
      homologyToDual _ _ (b.comparison s A a e sm d k hk p x) z
  rw [homologyToDual_natural_apply, D.strataComparison_eval, b.comparison_eval,
    b.quotientWeightZeroEquiv_apply]

include he hp in
/-- Equivariant perfect duality gives surjectivity onto the signed quotient homology. -/
theorem comparison_surjective :
    Function.Surjective (b.comparison s A a e sm d k hk p) :=
  Boundary.comparison_surjective _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.quotientWeightZeroEquiv s A a e sm k hk)
    (fixedPairing_perfect s A a d k p he hp)

include he hp in
/-- The kernel is the penultimate weight on the invariant cohomology. -/
theorem comparison_ker :
    LinearMap.ker (b.comparison s A a e sm d k hk p) =
      (singularInvariants s (2 * (d : ℤ) - k - 1) a).W (2 * (d : ℤ) - 1) :=
  Boundary.comparison_ker _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.quotientWeightZeroEquiv s A a e sm k hk)
    (fixedPairing_perfect s A a d k p he hp)

/-- The exact top weight of invariant cohomology. -/
def topWeightEquiv :
    Filtered.Graded (singularInvariants s (2 * (d : ℤ) - k - 1) a).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (b.quotientChains (Sp.pt s)) k hk :=
  topWeightBoundaryEquiv _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.quotientWeightZeroEquiv s A a e sm k hk)
    (fixedPairing_perfect s A a d k p he hp) (fixed_nonnegative s A a _ _ (by decide))

theorem comparison_factorization :
    (b.topWeightEquiv s A a e sm d k hk p he hp).toLinearMap.comp
      ((singularInvariants s (2 * (d : ℤ) - k - 1) a).projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound (fixedPairing s A a d k p)
          (fixedPairing_perfect s A a d k p he hp)
          (fixed_nonnegative s A a _ _ (by decide)))).toLinearMap =
      b.comparison s A a e sm d k hk p :=
  Boundary.comparison_factorization _ (fixedOrdinary s a) (fixedSupports s A a) d k hk
    (fixedPairing s A a d k p) (b.quotientWeightZeroEquiv s A a e sm k hk)
    (fixedPairing_perfect s A a d k p he hp) (fixed_nonnegative s A a _ _ (by decide))

end ClosedFamily.LabelAction

end StackMHS.Boundary
