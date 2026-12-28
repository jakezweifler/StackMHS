module

import StackMHS.Boundary.AtlasEtaleBoundary

open AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Descent.Groupoid
open NCAtlas

noncomputable section

#check etaleTrace
#check etalePoincare
#check etalePoincareIso
#check etaleBoundary_top
#check etaleBoundary_surjective
#print axioms pairToChart_leftInverse
#print axioms chartToPair_projector
#print axioms etaleTrace_perfect
#print axioms etalePoincare
#print axioms etalePoincareIso
#print axioms etalePoincareIso_linear
#print axioms etaleBoundary_eval
#print axioms etaleBoundary_surjective
#print axioms etaleBoundary_ker
#print axioms etaleBoundary_weight_top
#print axioms etaleBoundary_top
#print axioms etaleBoundary_factorization

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper A.groupoid.objects.hom]
    [IsProper (source A.groupoid).hom]
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)

example (i m : ℤ) (h : i + m = 2 * (d : ℤ)) :
    A.ordinary i ≃ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  A.etalePoincare (RingHom.id ℂ) hd h

example (k : ℤ) (hk : -1 ≤ k) (z : reducedHomology A.boundary.chains k hk) :
    ∃ x : A.ordinary (2 * (d : ℤ) - k - 1),
      A.etaleBoundary hd k hk (show (2 * (d : ℤ) - k - 1) + k + 1 = 2 * (d : ℤ) by omega) x = z :=
  A.etaleBoundary_surjective hd k hk _ z
