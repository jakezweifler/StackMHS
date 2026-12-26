module

import StackMHS.Boundary.ClosedWeights
import StackMHS.Geometry.Mixed

/-! Test the closed cover comparison using the assembled geometric theory. -/

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti

#check @ClosedFamily.stratum
#check @ClosedFamily.SmoothIntersections
#check @ClosedFamily.smooth_level
#check @ClosedFamily.weightZeroEquiv
#check @ClosedFamily.relativePositiveEquiv
#print axioms ClosedFamily.stratumIso
#print axioms ClosedFamily.smooth_stratum
#print axioms ClosedFamily.charts_cover
#print axioms ClosedFamily.chartIso
#print axioms ClosedFamily.smooth_level
#print axioms ClosedFamily.quasiProjective_level
#print axioms ClosedFamily.projective_level
#print axioms ClosedFamily.weightZeroEquiv
#print axioms ClosedFamily.weightZeroEquiv_naturality
#print axioms ClosedFamily.relativePositiveEquiv

noncomputable section

namespace StackMHS.Boundary.Tests

variable {K : Type} [Field K] (s : K →+* ℂ) {Z X : SchFT K}
  (D : ClosedFamily Z (Fin 3)) [∀ k, IsQuasiProjective (D.piece k).π]
  (sm : D.SmoothIntersections)

/-- A repeated label does not introduce a self-intersection hypothesis. -/
example : D.stratum ![0, 1, 0] ≅ D.stratum ![1, 0] :=
  D.stratumIso _ _ (by ext x; fin_cases x <;> decide)

/-- The assembled comparison for a union of three smooth strata in
a smooth ambient scheme, no other geometric input. -/
def threePieces (u : Z ⟶ X) [Smooth X.π] [IsQuasiProjective X.π] :
    (D.cochains s).homology 2 ≃ₗ[ℚ] (relativeMHS s 3 u).W 0 :=
  D.relativePositiveEquiv s sm u 2 (by decide)

#check @threePieces
#print axioms threePieces

end StackMHS.Boundary.Tests
