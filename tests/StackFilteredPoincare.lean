module

import StackMHS.Boundary.StackFilteredPoincare

noncomputable section

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open StackMHS.SFTStack
open scoped StackMHS.Betti

universe w

#check @ClosedFamily.LabelAction.stackPoincareComparison_ker
#check @ClosedFamily.LabelAction.stackPoincareTopWeightEquiv
#check @ClosedFamily.LabelAction.stackPoincareComparison_factorization
#print axioms ClosedFamily.LabelAction.stackPoincareWeightTop
#print axioms ClosedFamily.LabelAction.stackPoincareComparison_ker
#print axioms ClosedFamily.LabelAction.stackPoincareTopWeightEquiv
#print axioms ClosedFamily.LabelAction.stackPoincareComparison_factorization

variable {G : Type} [Group G] [Finite G] {U : SchFT ℂ} (A : Compactification U)
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ)) (hU : B.Contains U.X)
    (a : G →* End U) {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : D.LabelAction A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (hd : ∀ x : U.X, U.π.rdim x = 2)

include hd in
/-- On a complex quotient surface the degree-one comparison has kernel W₃. -/
example :
    LinearMap.ker (b.stackPoincareComparison.{w} (RingHom.id ℂ) A a hS hU e sm 2 1 (by decide)) =
      (H (RingHom.id ℂ) 2 (FiniteAction.stack.{w} hS hU a)).str.W 3 :=
  b.stackPoincareComparison_ker.{w} (RingHom.id ℂ) A a hS hU e sm 2 1 (by decide) hd

include e sm hd in
/-- The corresponding top weight of H² is signed orbit homology in degree one. -/
example :
    Filtered.Graded (H (RingHom.id ℂ) 2 (FiniteAction.stack.{w} hS hU a)).str.W 4 ≃ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt (RingHom.id ℂ))).chains 1 (by decide) :=
  b.stackPoincareTopWeightEquiv.{w} (RingHom.id ℂ) A a hS hU e sm 2 1 (by decide) hd
