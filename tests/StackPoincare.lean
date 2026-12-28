module

import StackMHS.Boundary.StackPoincare

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open StackMHS.SFTStack
open scoped StackMHS.Betti

universe w

#check @ClosedFamily.LabelAction.stackPoincareComparison
#check @ClosedFamily.LabelAction.stackPoincareComparison_surjective
#print axioms ClosedFamily.LabelAction.stackPoincareComparison
#print axioms ClosedFamily.LabelAction.stackPoincareComparison_surjective
#print axioms ClosedFamily.LabelAction.stackPoincareComparison_projection
#print axioms ClosedFamily.LabelAction.stackPoincareComparison_eq

/-- Every signed orbit class in degree one on a complex surface has a lift
in H² of the finite quotient stack. -/
example {G : Type} [Group G] [Finite G] {U : SchFT ℂ} (A : Compactification U)
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ)) (hU : B.Contains U.X)
    (a : G →* End U) {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : D.LabelAction A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (hd : ∀ x : U.X, U.π.rdim x = 2) :
    ∀ y : reducedHomology (b.orbitComplex (Sp.pt (RingHom.id ℂ))).chains 1 (by decide),
      ∃ x : H (RingHom.id ℂ) 2 (FiniteAction.stack.{w} hS hU a),
        b.stackPoincareComparison.{w} (RingHom.id ℂ) A a hS hU e sm 2 1 (by decide) x = y :=
  b.stackPoincareComparison_surjective.{w} (RingHom.id ℂ) A a hS hU e sm 2 1 (by decide) hd
