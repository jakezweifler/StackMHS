module

public import StackMHS.Boundary.Poincare
public import StackMHS.Duality.Filtered

/-!
# The top weight of ordinary cohomology and boundary homology

The geometric pairing into ℚ(−d) induces the rational boundary comparison.
Its kernel is W₂d₋₁, and its factorization through grᵂ₂d identifies that
graded piece with reduced homology. Both results persist on taking finite
group invariants and passing to the signed orbit complex.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Boundary

namespace Compactified

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) [Smooth A.ambient.π] (d : ℕ) (k : ℤ)
  (hd : ∀ x : U.X, U.π.rdim x = d)

/-- The geometric Poincaré pairing in complementary boundary degrees, as
a morphism to the Tate line. -/
def boundaryPairingMHS :
    MHS.Hom ((schemeMHS s (2 * (d : ℤ) - k - 1) U).tensor
      (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))) :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  letI : Smooth U.π := by rw [← A.j.over]; infer_instance
  poincareMHS s U (show 2 * (d : ℤ) - k - 1 + (k + 1) = 2 * (d : ℤ) by omega) hd

theorem boundaryPairingMHS_curry :
    TensorProduct.curry (boundaryPairingMHS s A d k hd).toLinearMap = boundaryPairing s A d k :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  letI : Smooth U.π := by rw [← A.j.over]; infer_instance
  poincareMHS_curry s U (show 2 * (d : ℤ) - k - 1 + (k + 1) = 2 * (d : ℤ) by omega) hd

theorem boundaryPairingMHS_perfect :
    (TensorProduct.curry (boundaryPairingMHS s A d k hd).toLinearMap).IsPerfPair := by
  rw [boundaryPairingMHS_curry]
  exact boundaryPairing_perfect s A d k hd

theorem boundaryPairingMHS_equivariant {G : Type} [Group G] [Finite G]
    (a : G →* End U) : EquivariantPairing s A a d k (boundaryPairingMHS s A d k hd) := by
  intro g x y
  change TensorProduct.curry (boundaryPairingMHS s A d k hd).toLinearMap
      (singularAction s (2 * (d : ℤ) - k - 1) a g x) (supportAction s A a (k + 1) g y) =
    TensorProduct.curry (boundaryPairingMHS s A d k hd).toLinearMap x y
  rw [boundaryPairingMHS_curry]
  exact boundaryPairing_invariant s A d k hd a g x y

include A hd in
theorem poincareWeightTop :
    (schemeMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ)) = ⊤ :=
  MHS.topWeight_bound (boundaryPairingMHS s A d k hd)
    (boundaryPairingMHS_perfect s A d k hd) (nonnegative s A _ _ (by decide))

include A hd in
theorem fixedPoincareWeightTop {G : Type} [Group G] [Finite G] (a : G →* End U) :
    (singularInvariants s (2 * (d : ℤ) - k - 1) a).W (2 * (d : ℤ)) = ⊤ :=
  MHS.topWeight_bound (fixedPairing s A a d k (boundaryPairingMHS s A d k hd))
    (fixedPairing_perfect s A a d k _ (boundaryPairingMHS_equivariant s A d k hd a)
      (boundaryPairingMHS_perfect s A d k hd))
    (fixed_nonnegative s A a _ _ (by decide))

end Compactified

namespace ClosedFamily

open Compactified (boundaryPairingMHS boundaryPairingMHS_curry boundaryPairingMHS_perfect
  boundaryPairingMHS_equivariant poincareWeightTop fixedPoincareWeightTop)

section Scheme

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) {ι : Type} [Finite ι] (D : ClosedFamily A.boundary ι)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
  (d : ℕ) (k : ℤ) (hk : -1 ≤ k) (hd : ∀ x : U.X, U.π.rdim x = d)

theorem strataPoincareComparison_eq :
    D.strataPoincareComparison s A sm d k hk =
      D.strataComparison s A sm d k hk (boundaryPairingMHS s A d k hd) := by
  unfold strataPoincareComparison
  rw [← boundaryPairingMHS_curry s A d k hd, D.rationalStrataComparison_eq]

include hd in
theorem strataPoincareComparison_ker :
    LinearMap.ker (D.strataPoincareComparison s A sm d k hk) =
      (schemeMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ) - 1) := by
  rw [D.strataPoincareComparison_eq s A sm d k hk hd]
  exact D.strataComparison_ker s A sm d k hk _ (boundaryPairingMHS_perfect s A d k hd)

/-- Reduced homology of the ordered strata computes the weight-2d quotient. -/
def strataPoincareTopWeightEquiv :
    Filtered.Graded (schemeMHS s (2 * (d : ℤ) - k - 1) U).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (D.strata (Sp.pt s) A.inclusion).chains k hk :=
  D.strataTopWeightEquiv s A sm d k hk _ (boundaryPairingMHS_perfect s A d k hd)

theorem strataPoincareComparison_factorization :
    (D.strataPoincareTopWeightEquiv s A sm d k hk hd).toLinearMap.comp
      ((schemeMHS s (2 * (d : ℤ) - k - 1) U).projectTopWeight (2 * (d : ℤ))
        (poincareWeightTop s A d k hd)).toLinearMap =
      D.strataPoincareComparison s A sm d k hk :=
  (D.strataComparison_factorization s A sm d k hk _ (boundaryPairingMHS_perfect s A d k hd)).trans
    (D.strataPoincareComparison_eq s A sm d k hk hd).symm

end Scheme

namespace LabelAction

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
  {U : SchFT K} (A : Compactification U) (a : G →* End U)
  {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι} (b : LabelAction D A.inclusion G)
  (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
  (d : ℕ) (k : ℤ) (hk : -1 ≤ k) (hd : ∀ x : U.X, U.π.rdim x = d)

theorem orbitPoincareComparison_eq :
    b.orbitPoincareComparison s A a e sm d k hk =
      b.orbitComparison s A a e sm d k hk (boundaryPairingMHS s A d k hd) := by
  unfold orbitPoincareComparison
  rw [← boundaryPairingMHS_curry s A d k hd, b.rationalOrbitComparison_eq]

include hd in
theorem orbitPoincareComparison_ker :
    LinearMap.ker (b.orbitPoincareComparison s A a e sm d k hk) =
      (singularInvariants s (2 * (d : ℤ) - k - 1) a).W (2 * (d : ℤ) - 1) := by
  rw [b.orbitPoincareComparison_eq s A a e sm d k hk hd]
  exact b.orbitComparison_ker s A a e sm d k hk _ (boundaryPairingMHS_equivariant s A d k hd a)
    (boundaryPairingMHS_perfect s A d k hd)

/-- The top weight of the fixed substructure computes signed orbit homology. -/
def orbitPoincareTopWeightEquiv :
    Filtered.Graded (singularInvariants s (2 * (d : ℤ) - k - 1) a).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  b.orbitTopWeightEquiv s A a e sm d k hk _ (boundaryPairingMHS_equivariant s A d k hd a)
    (boundaryPairingMHS_perfect s A d k hd)

theorem orbitPoincareComparison_factorization :
    (b.orbitPoincareTopWeightEquiv s A a e sm d k hk hd).toLinearMap.comp
      ((singularInvariants s (2 * (d : ℤ) - k - 1) a).projectTopWeight (2 * (d : ℤ))
        (fixedPoincareWeightTop s A d k hd a)).toLinearMap =
      b.orbitPoincareComparison s A a e sm d k hk :=
  (b.orbitComparison_factorization s A a e sm d k hk _
    (boundaryPairingMHS_equivariant s A d k hd a) (boundaryPairingMHS_perfect s A d k hd)).trans
    (b.orbitPoincareComparison_eq s A a e sm d k hk hd).symm

end LabelAction

end ClosedFamily

end StackMHS.Boundary
