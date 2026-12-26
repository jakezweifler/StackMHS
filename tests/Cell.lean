module

import StackMHS.Hodge.CellExact
import StackMHS.Hodge.CellBounds

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence StackMHS

#check @Geometry.denseCompactification
#check @Geometry.affineCompactification
#print axioms Resolution.assembled
#print axioms Deligne.ValDensity.assembled
#print axioms Geometry.denseCompactification
#print axioms Geometry.affineCompactification

namespace StackMHS.Betti

#check @cellMHS
#check @cellFunctor
#check @cellPullAlong
#check @weight_cone_exact
#check @smoothProjective_pure
#check @smoothQuasiProjective_lower
#check @scheme_zero_eq
#print axioms cellMHS
#print axioms map_cellMHS_F
#print axioms cellMHS_G
#print axioms cellFunctor
#print axioms cellPullAlong
#print axioms cellDelta
#print axioms coneRight_exact
#print axioms coneMiddle_exact
#print axioms coneLeft_exact
#print axioms weight_cone_exact
#print axioms grWeight_cone_exact
#print axioms hodge_cone_exact
#print axioms scheme_zero_eq
#print axioms smoothProjective_pure
#print axioms smoothQuasiProjective_lower
#print axioms scheme_upper

section

-- These are specializations of the conditional geometric layer.
set_option linter.concreteInstances false
variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
  (X Y : Cell (SchFT K)) (i w : ℤ)

/-- Rational strictness in the actual geometric weight filtration. -/
example (f : X ⟶ Y) :
    (Y.W s ℚ i w).map (Cell.pullB (Sp.pt s) ℚ i f) =
      LinearMap.range (Cell.pullB (Sp.pt s) ℚ i f) ⊓ X.W s ℚ i w :=
  (cellPull s i f).strictW w

example (A : SchFT K) : (cellMHS (Cell.single A) s 0).IsPure 0 := by
  rw [scheme_zero_eq]
  exact singleH0_pure _ _

example (A : SchFT K) [Smooth A.π] [IsProjective A.π] :
    (cellMHS (Cell.single A) s 2).W 1 = ⊥ :=
  (smoothProjective_pure s 2 A).below _ (by decide)

end
end StackMHS.Betti
