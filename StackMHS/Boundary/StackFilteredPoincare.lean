module

public import StackMHS.Boundary.FilteredPoincare
public import StackMHS.Boundary.StackPoincare

/-!
# The top weight of a finite quotient stack

The Poincaré comparison from cohomology of [U/G] has kernel W₂d₋₁ and
induces the signed orbit homology isomorphism on grᵂ₂d.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open StackMHS.Betti StackMHS.SFTStack
open scoped StackMHS.Betti

universe w

namespace StackMHS.Boundary.ClosedFamily.LabelAction

open Compactified (boundaryPairingMHS_curry boundaryPairingMHS_perfect
  boundaryPairingMHS_equivariant poincareWeightTop)

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
    {U : SchFT K} (A : Compactification U) (a : G →* End U)
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp K)) (hU : B.Contains U.X)
    {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : LabelAction D A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (d : ℕ) (k : ℤ) (hk : -1 ≤ k) (hd : ∀ x : U.X, U.π.rdim x = d)

omit [IsQuasiProjective A.ambient.π] in
include A hd in
theorem stackPoincareWeightTop :
    (H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a)).str.W (2 * (d : ℤ)) = ⊤ :=
  MHSCat.weight_top_of_mono (FiniteAction.stackRestriction.{w} s (2 * (d : ℤ) - k - 1) hS hU a)
    (poincareWeightTop s A d k hd)

include hd in
/-- The kernel of the geometric map on stack cohomology is W₂d₋₁. -/
theorem stackPoincareComparison_ker :
    LinearMap.ker (b.stackPoincareComparison.{w} s A a hS hU e sm d k hk) =
      (H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a)).str.W (2 * (d : ℤ) - 1) := by
  rw [b.stackPoincareComparison_eq.{w} s A a hS hU e sm d k hk _
    (boundaryPairingMHS_curry s A d k hd)]
  exact b.stackComparison_ker s A a hS hU e sm d k hk _
    (boundaryPairingMHS_equivariant s A d k hd a) (boundaryPairingMHS_perfect s A d k hd)

/-- The induced top-weight isomorphism for the actual finite quotient stack. -/
def stackPoincareTopWeightEquiv :
    Filtered.Graded (H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a)).str.W
      (2 * (d : ℤ)) ≃ₗ[ℚ] reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  b.stackTopWeightEquiv s A a hS hU e sm d k hk _
    (boundaryPairingMHS_equivariant s A d k hd a) (boundaryPairingMHS_perfect s A d k hd)

/-- Projecting to the top weight and applying the isomorphism recovers
the rational comparison map on all cohomology classes. -/
theorem stackPoincareComparison_factorization :
    (b.stackPoincareTopWeightEquiv.{w} s A a hS hU e sm d k hk hd).toLinearMap.comp
      ((H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a)).str.projectTopWeight
        (2 * (d : ℤ)) (stackPoincareWeightTop.{w} s A a hS hU d k hd)).toLinearMap =
      b.stackPoincareComparison.{w} s A a hS hU e sm d k hk := by
  apply LinearMap.ext
  intro x
  exact LinearMap.congr_fun (b.orbitPoincareComparison_factorization s A a e sm d k hk hd)
    (MHSCat.hom (FiniteAction.stackInvariants.{w} s (2 * (d : ℤ) - k - 1) hS hU a).hom x)

end StackMHS.Boundary.ClosedFamily.LabelAction
