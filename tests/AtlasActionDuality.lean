module

import StackMHS.Boundary.AtlasActionDuality

open AlgebraicGeometry CategoryTheory Stacks.Divisors StackMHS StackMHS.Boundary
open Compactification.Action

#check ncPoincare
#check ncPoincareIso
#check ncBoundary
#print axioms ncPoincare
#print axioms ncPoincareIso
#print axioms ncPoincareIso_linear
#print axioms ncBoundary_surjective
#print axioms ncBoundary_ker

variable {G : Type} [Group G] [Finite G] {U : SchFT ℂ}
    {X : Compactification U} {a : G →* End U} (r : X.Action a)
    (hD : IsNormalCrossingsDivisor X.ideal) [Smooth X.ambient.π]
    {d : ℕ} (hd : ∀ x : U.X, U.π.rdim x = d)

example (k : ℤ) (hk : -1 ≤ k)
    (z : reducedHomology (r.ncAtlas hD).boundary.chains k hk) :
    ∃ x : (r.ncAtlas hD).ordinary (2 * (d : ℤ) - k - 1),
      r.ncBoundary hD hd k hk (show (2 * (d : ℤ) - k - 1) + k + 1 = 2 * (d : ℤ) by omega) x = z :=
  r.ncBoundary_surjective hD hd k hk _ z
