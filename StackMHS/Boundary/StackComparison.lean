module

public import StackMHS.Hodge.FiniteQuotient
public import StackMHS.Boundary.PresentationComparison

/-!
# The signed orbit comparison for actual finite quotient stacks

The stack [U/G] is formed by the pinned Stacks quotient construction.
Its atlas-independent nerve cohomology carries the MHS of `SFTStack.H`.
Under the compactification, cover and scheme duality hypotheses below,
the signed orbit chain complex receives the surjection from this MHS.
No pairing or cohomological comparison on the quotient is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open StackMHS.Betti StackMHS.SFTStack
open scoped StackMHS.Betti

universe w

namespace StackMHS

namespace Boundary.ClosedFamily.LabelAction

open Compactified (supports EquivariantPairing)

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
    {U : SchFT K} (A : Compactification U) (a : G →* End U)
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp K)) (hU : B.Contains U.X)
    {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : LabelAction D A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
    (p : MHS.Hom ((schemeMHS s (2 * (d : ℤ) - k - 1) U).tensor
      (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
    (he : EquivariantPairing s A a d k p)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- Comparison for the stack, in the complementary degree 2d−k−1. -/
def stackComparison :
    H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a) →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  b.presentationComparison s A a (FiniteAction.stackIso.{w} hS hU a) e sm d k hk p

include he hp in
theorem stackComparison_surjective :
    Function.Surjective (b.stackComparison.{w} s A a hS hU e sm d k hk p) :=
  b.presentationComparison_surjective s A a (FiniteAction.stackIso.{w} hS hU a)
    e sm d k hk p he hp

include he hp in
theorem stackComparison_ker :
    LinearMap.ker (b.stackComparison.{w} s A a hS hU e sm d k hk p) =
      (H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a)).str.W (2 * (d : ℤ) - 1) :=
  b.presentationComparison_ker s A a (FiniteAction.stackIso.{w} hS hU a)
    e sm d k hk p he hp

/-- The top graded piece of the quotient stack computes signed orbit homology. -/
def stackTopWeightEquiv :
    Filtered.Graded (H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a)).str.W
      (2 * (d : ℤ)) ≃ₗ[ℚ] reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  b.presentationTopWeightEquiv s A a (FiniteAction.stackIso.{w} hS hU a)
    e sm d k hk p he hp

end Boundary.ClosedFamily.LabelAction

end StackMHS
