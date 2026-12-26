module

import StackMHS.Boundary.StrataComparison
import StackMHS.Geometry.Mixed

/-! Signed chains of actual intersections, with the geometric theory assembled. -/

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti

#check @ClosedFamily.stratumCells
#check @ClosedFamily.stratumCells_pull
#check @ClosedFamily.StratumCell
#check @ClosedFamily.boundary_stratum
#check @ClosedFamily.strataWeightZeroEquiv
#check @ClosedFamily.strataComparison_surjective
#check @ClosedFamily.strataTopWeightEquiv

#print axioms ClosedFamily.stratumCells
#print axioms ClosedFamily.stratumCells_pull
#print axioms ClosedFamily.stratumCells_augmentation
#print axioms ClosedFamily.stratumCells_fixed
#print axioms ClosedFamily.generator_eq_zero_of_repeat
#print axioms ClosedFamily.chains_ext
#print axioms ClosedFamily.higher_chains_zero
#print axioms ClosedFamily.higher_homology_zero
#print axioms ClosedFamily.higher_cohomology_zero
#print axioms Branches.Hom.chainsIso
#print axioms ClosedFamily.strataIn_injective
#print axioms ClosedFamily.strataIn_pull
#print axioms ClosedFamily.generator_eq_zero_of_not_strata
#print axioms ClosedFamily.strataIso
#print axioms ClosedFamily.strataIso_generator
#print axioms ClosedFamily.finite_strata_chains
#print axioms ClosedFamily.boundary_stratum
#print axioms ClosedFamily.boundary_augmentation
#print axioms ClosedFamily.relabel_free
#print axioms ClosedFamily.strataWeightZeroEquiv
#print axioms ClosedFamily.strataWeightZeroEquiv_pull
#print axioms ClosedFamily.higher_compact_weight_zero
#print axioms ClosedFamily.strataComparison_eval
#print axioms ClosedFamily.strataComparison_surjective
#print axioms ClosedFamily.strataComparison_ker
#print axioms ClosedFamily.strataTopWeightEquiv
#print axioms ClosedFamily.strataComparison_factorization
#print axioms ClosedFamily.strataComparison_include

noncomputable section

namespace StackMHS.Boundary.Tests

variable {K : Type} [Field K] (s : K →+* ℂ) {U : SchFT K} (A : Compactification U)
  (D : ClosedFamily A.boundary (Fin 3))

/-- A nonconsecutive repeated label gives a zero signed triangle. -/
example (x : ZerothHomotopy ((D.stratum ![0, 1, 0]).pt (Sp.pt s))) :
    (D.branches (Sp.pt s) A.inclusion).generator
      (D.stratumCells (Sp.pt s) A.inclusion 2 ⟨![0, 1, 0], x⟩) = 0 :=
  D.generator_eq_zero_of_repeat _ _ _ _ (fun h =>
    (show (0 : Fin 3) ≠ 2 by decide) (h rfl))

/-- There are no tetrahedra in the complex on three pieces. -/
example : IsEmpty ((D.strata (Sp.pt s) A.inclusion).Cell 4) :=
  D.empty_strata (Sp.pt s) A.inclusion (n := 4) (by rw [Nat.card_fin]; decide)

variable [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

include sm in
theorem threePiecesWeightZero :
    (Compactified.supports s A 4).str.W 0 = ⊥ :=
  D.higher_compact_weight_zero s A sm 4 (by rw [Nat.card_fin]; decide)

/-- The dimension-two, reduced-degree-one specialization. The only
duality input is the displayed perfect pairing in mixed Hodge structures. -/
theorem surfaceSurjection
    (p : MHS.Hom ((singularMHS s 2 U).tensor (Compactified.supports s A 2).str) (MHS.tate (-2)))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    Function.Surjective (D.strataComparison s A sm 2 1 (by decide) p) :=
  D.strataComparison_surjective s A sm 2 1 (by decide) p hp

#check @threePiecesWeightZero
#check @surfaceSurjection
#print axioms threePiecesWeightZero
#print axioms surfaceSurjection

end StackMHS.Boundary.Tests
