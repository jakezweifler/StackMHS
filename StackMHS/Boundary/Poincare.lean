module

public import StackMHS.Duality.Poincare
public import StackMHS.Boundary.RationalOrbit
public import StackMHS.Geometry.Mixed

/-!
# Poincaré duality and the boundary comparison

For a smooth open scheme of pure dimension d, Poincaré duality in
complementary degrees 2d−k−1 and k+1 transposes the inclusion of the
weight-zero classes in compactly supported cohomology. This gives a
surjection onto reduced boundary homology. Simultaneous invariance of the
pairing gives the analogous result for the signed orbit complex.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex
open OAI.NumberTheory.Transcendence.Betti StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Boundary

namespace Compactified

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) (d : ℕ) (k : ℤ)

/-- The given compactification witnesses the existence of compact supports.
The pairing is the geometric one in the two boundary degrees. -/
def boundaryPairing :
    cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ] supports s A (k + 1) →ₗ[ℚ] ℚ :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  poincarePairing s U (show 2 * (d : ℤ) - k - 1 + (k + 1) = 2 * (d : ℤ) by omega)

variable [Smooth A.ambient.π] (hd : ∀ x : U.X, U.π.rdim x = d)

include hd in
theorem boundaryPairing_perfect : (boundaryPairing s A d k).IsPerfPair :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  letI : Smooth U.π := by rw [← A.j.over]; infer_instance
  poincarePairing_perfect s U
    (show 2 * (d : ℤ) - k - 1 + (k + 1) = 2 * (d : ℤ) by omega) hd

include hd in
theorem boundaryPairing_invariant {G : Type} [Group G] (a : G →* CategoryTheory.End U)
    (g : G) (x : cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1))
    (y : supports s A (k + 1)) :
    boundaryPairing s A d k (singularAction s (2 * (d : ℤ) - k - 1) a g x)
      (supportAction s A a (k + 1) g y) = boundaryPairing s A d k x y :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  letI : Smooth U.π := by rw [← A.j.over]; infer_instance
  poincarePairing_invariant s U
    (show 2 * (d : ℤ) - k - 1 + (k + 1) = 2 * (d : ℤ) by omega) hd a g x y

end Compactified

namespace ClosedFamily

open Compactified (boundaryPairing boundaryPairing_perfect boundaryPairing_invariant)

section Scheme

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K}
  (A : Compactification U) {ι : Type} [Finite ι] (D : ClosedFamily A.boundary ι)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
  (d : ℕ) (k : ℤ) (hk : -1 ≤ k)

/-- Compare singular cohomology with reduced homology of the ordered strata. -/
def strataPoincareComparison :
    cohom ℚ (U.pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (D.strata (Sp.pt s) A.inclusion).chains k hk :=
  D.rationalStrataComparison s A sm d k hk (boundaryPairing s A d k)

theorem strataPoincareComparison_surjective (hd : ∀ x : U.X, U.π.rdim x = d) :
    Function.Surjective (D.strataPoincareComparison s A sm d k hk) :=
  D.rationalStrataComparison_surjective s A sm d k hk (boundaryPairing s A d k)
    (boundaryPairing_perfect s A d k hd)

end Scheme

namespace LabelAction

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
  {U : SchFT K} (A : Compactification U) (a : G →* CategoryTheory.End U)
  {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι} (b : LabelAction D A.inclusion G)
  (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
  (d : ℕ) (k : ℤ) (hk : -1 ≤ k)

/-- Compare invariant cohomology with signed orbit homology. -/
def orbitPoincareComparison :
    (singularAction s (2 * (d : ℤ) - k - 1) a).invariants →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  b.rationalOrbitComparison s A a e sm d k hk (boundaryPairing s A d k)

theorem orbitPoincareComparison_projection
    (x : (singularAction s (2 * (d : ℤ) - k - 1) a).invariants) :
    homologyMap (b.action (Sp.pt s)).projection.chainsMap (augmentedDegree k hk)
      (D.strataPoincareComparison s A sm d k hk x.val) =
    b.orbitPoincareComparison s A a e sm d k hk x :=
  b.rationalOrbitComparison_projection s A a e sm d k hk (boundaryPairing s A d k) x

theorem orbitPoincareComparison_surjective (hd : ∀ x : U.X, U.π.rdim x = d) :
    Function.Surjective (b.orbitPoincareComparison s A a e sm d k hk) :=
  b.rationalOrbitComparison_surjective s A a e sm d k hk (boundaryPairing s A d k)
    (boundaryPairing_invariant s A d k hd a) (boundaryPairing_perfect s A d k hd)

end LabelAction

end ClosedFamily

end StackMHS.Boundary
