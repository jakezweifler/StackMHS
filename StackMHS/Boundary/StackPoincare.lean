module

public import StackMHS.Boundary.Poincare
public import StackMHS.Boundary.StackComparison
public import StackMHS.Hodge.QuotientSupports

/-!
# The rational boundary surjection for finite quotient stacks

Compute cohomology of [U/G] by invariants and apply the comparison for
the signed orbit complex. Poincaré duality is used on U. Its rational
pairing suffices for surjectivity. The comparison agrees with the
filtered construction whenever this pairing lifts to mixed Hodge structures.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry HomologicalComplex
open StackMHS.Betti StackMHS.SFTStack
open scoped StackMHS.Betti

universe w

namespace StackMHS.Boundary.ClosedFamily.LabelAction

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
    {U : SchFT K} (A : Compactification U) (a : G →* CategoryTheory.End U)
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp K)) (hU : B.Contains U.X)
    {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : LabelAction D A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (d : ℕ) (k : ℤ) (hk : -1 ≤ k)

/-- From cohomology of the quotient stack to reduced homology of the signed
orbit complex, using the geometric pairing on the open scheme. -/
def stackPoincareComparison :
    H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a) →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  (b.orbitPoincareComparison s A a e sm d k hk).comp
    (MHSCat.forget.mapIso (FiniteAction.stackInvariants.{w} s (2 * (d : ℤ) - k - 1)
      hS hU a)).toLinearEquiv.toLinearMap

/-- In pure dimension d every signed orbit homology class lifts to an
ordinary rational cohomology class of [U/G] in degree 2d−k−1. -/
theorem stackPoincareComparison_surjective (hd : ∀ x : U.X, U.π.rdim x = d) :
    Function.Surjective (b.stackPoincareComparison.{w} s A a hS hU e sm d k hk) :=
  (b.orbitPoincareComparison_surjective s A a e sm d k hk hd).comp
    (MHSCat.forget.mapIso (FiniteAction.stackInvariants.{w} s (2 * (d : ℤ) - k - 1)
      hS hU a)).toLinearEquiv.surjective

/-- Restricting to the atlas, applying the scheme comparison and projecting
to the orbit complex computes the stack comparison. -/
theorem stackPoincareComparison_projection
    (x : H s (2 * (d : ℤ) - k - 1) (FiniteAction.stack.{w} hS hU a)) :
    homologyMap (b.action (Sp.pt s)).projection.chainsMap (augmentedDegree k hk)
      (D.strataPoincareComparison s A sm d k hk
        (MHSCat.hom (FiniteAction.stackRestriction.{w} s (2 * (d : ℤ) - k - 1) hS hU a) x)) =
      b.stackPoincareComparison.{w} s A a hS hU e sm d k hk x :=
  b.orbitPoincareComparison_projection s A a e sm d k hk
    (MHSCat.hom (FiniteAction.stackInvariants.{w} s (2 * (d : ℤ) - k - 1) hS hU a).hom x)

/-- A filtered lift of the geometric pairing gives exactly the same map. -/
theorem stackPoincareComparison_eq
    (q : MHS.Hom ((schemeMHS s (2 * (d : ℤ) - k - 1) U).tensor
      (Compactified.supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
    (hq : TensorProduct.curry q.toLinearMap = Compactified.boundaryPairing s A d k) :
    b.stackPoincareComparison.{w} s A a hS hU e sm d k hk =
      b.stackComparison.{w} s A a hS hU e sm d k hk q := by
  unfold stackPoincareComparison orbitPoincareComparison
  rw [← hq, b.rationalOrbitComparison_eq]
  rfl

end StackMHS.Boundary.ClosedFamily.LabelAction
