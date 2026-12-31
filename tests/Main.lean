module

import StackMHS.Main

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack StackMHS StackMHS.Boundary

universe w

#check @StackMHS.Main.schemes
#check @StackMHS.Main.smoothProjective
#check @StackMHS.Main.stackWeights
#check @StackMHS.Main.smoothStack
#check @StackMHS.Main.openComparison
#check @StackMHS.Main.topWeight

-- An application using only the public import. Every boundary class has a
-- singular preimage with the stated degree.
example (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))
    {d n : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    (k : ℤ) (hk : -1 ≤ k) (hi : (n : ℤ) + k + 1 = 2 * (d : ℤ))
    (z : reducedHomology A.boundary.chains k hk) :
    ∃ x : HsingQ A.openOrbit n, A.orbitBoundary hS hp hd k hk hi x = z :=
  A.orbitBoundary_surjective hS hp hd k hk hi z

#print axioms StackMHS.Main.schemes
#print axioms StackMHS.Main.smoothProjective
#print axioms StackMHS.Main.stackWeights
#print axioms StackMHS.Main.smoothStack
#print axioms StackMHS.Main.openComparison
#print axioms StackMHS.Main.topWeight
