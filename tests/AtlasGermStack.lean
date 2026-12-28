module

import StackMHS.Boundary.AtlasGermStack

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS StackMHS.Boundary

universe w

noncomputable section

local notation "s" => RingHom.id ℂ

-- Only the ambient stack is assumed proper.
variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)

example (m : ℤ) :
    SFTStack.H s (2*d-m) (A.interiorStack.{w} hS) ≃ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  A.stackPoincare hS hp hd (sub_add_cancel (2*(d : ℤ)) m)

example (m : ℤ) :
    (A.stackPairing hS hp hd (sub_add_cancel (2*(d : ℤ)) m)).IsPerfPair :=
  A.stackPairing_perfect hS hp hd _

example (k : ℤ) (hk : -1 ≤ k) :
    Function.Surjective (A.stackBoundary hS hp hd (i := 2*d-k-1) k hk (by omega)) :=
  A.stackBoundary_surjective hS hp hd k hk _

#check @NCAtlas.stackCup
#check @NCAtlas.stackIntegral
#check @NCAtlas.stackPairing_perfect
#check @NCAtlas.stackPoincare
#check @NCAtlas.stackBoundary_surjective
#check @NCAtlas.stackBoundary_eval
#print axioms NCAtlas.properOrbit
#print axioms NCAtlas.stackCup
#print axioms NCAtlas.stackIntegral
#print axioms NCAtlas.stackPairing_apply
#print axioms NCAtlas.stackPairing_perfect
#print axioms NCAtlas.stackPoincare
#print axioms NCAtlas.stackBoundary_surjective
#print axioms NCAtlas.stackBoundary_eval
