module

import StackMHS.Hodge.PresentationPairBounds

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS StackMHS.Presentation

#check Betti.SimplicialPair.weights
#check Betti.SimplicialPair.proper_upper
#check Presentation.Pair.weights
#check Presentation.Pair.localized_weights
#check Presentation.Pair.isZero_of_neg
#check Presentation.Pair.proper_upper

#print axioms StackMHS.Betti.SimplicialPair.weightsBetween
#print axioms StackMHS.Betti.SimplicialPair.weights
#print axioms StackMHS.Betti.SimplicialPair.proper_upper
#print axioms StackMHS.Presentation.Pair.weights
#print axioms StackMHS.Presentation.Pair.localized_weights
#print axioms StackMHS.Presentation.Pair.isZero_of_neg
#print axioms StackMHS.Presentation.Pair.proper_upper

variable {K : Type} [Field K] (s : K →+* ℂ) (P : Pair (Sp K))

example : IsZero (Pair.cohomology s (-1) P) :=
  Pair.isZero_of_neg s (-1) P (by decide)

example : (Pair.cohomology s 0 P).str.W 0 = ⊤ := by
  simpa only [mul_zero] using (Pair.weights s 0 P).2

example (i w : ℤ) (hw : w < 0) (Q : Pair.Localized (Sp K)) :
    ((Pair.localized s i).obj (op Q)).str.W w = ⊥ :=
  bot_unique ((((Pair.localized s i).obj (op Q)).str.monoW (show w ≤ -1 by omega)).trans
    (Pair.localized_weights s i Q).1.le)
