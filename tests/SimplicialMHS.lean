module

import StackMHS.Hodge.Simplicial
import StackMHS.Geometry.AnalyticInputs

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence StackMHS
open StackMHS.Descent.SimplicialBetti

#print axioms Analytic.FilteredComparison.assembled
#print axioms Analytic.Punctured.Calculation.assembled

namespace StackMHS.Betti
noncomputable section

#check @simplicialMHS
#check @truncationIso
#check @simplicial_isIso_iff
#check @simplicial_weight_bounds
#print axioms simplicialMHS
#print axioms simplicialPull
#print axioms simplicialFunctor
#print axioms compareTruncation_natural
#print axioms compareTruncation_trans
#print axioms truncationIso
#print axioms simplicial_isIso_iff
#print axioms simplicial_weight_bounds
#print axioms simplicial_zero_eq

set_option linter.concreteInstances false

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
    (X : SimplicialObject (SchFT K))

example : truncatedFunctor s 2 5 ≅ simplicialFunctor s 2 :=
  truncationIso s 2 (by decide)

example : (simplicialMHS s 0 X).IsPure 0 := by
  rw [simplicial_zero_eq]
  exact MHS.isPure_tateSpace _ _

example : (simplicialMHS s 1 X).W 2 = ⊤ :=
  (simplicial_weight_bounds s 1 X).2

end
end StackMHS.Betti
