import StackMHS.Boundary.SchemeComparison

/-! Check that geometry supplies row purity and that the remaining inputs are explicit. -/

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Weights
open OAI.NumberTheory.Transcendence

#check @SFTBranches.firstPageRowIso
#check @SFTBranches.firstPageDualIso
#check @SFTBranches.bottom_pure
#check @SFTBranches.pureRows
#check @SFTBranches.degenerates
#check @SFTBranches.weightZeroEquiv
#check @SFTBranches.comparison_surjective
#check @SFTBranches.comparison_ker
#check @SFTBranches.topWeightEquiv
#print axioms SFTBranches.firstPageRowIso
#print axioms SFTBranches.firstPageDualIso
#print axioms SFTBranches.bottom_pure
#print axioms SFTBranches.pureRows
#print axioms SFTBranches.degenerates
#print axioms SFTBranches.weightZeroEquiv
#print axioms SFTBranches.comparison_eval
#print axioms SFTBranches.comparison_surjective
#print axioms SFTBranches.comparison_ker
#print axioms SFTBranches.topWeightEquiv
#print axioms SFTBranches.comparison_factorization

set_option linter.concreteInstances false

namespace BoundarySchemeComparison

variable {K : Type} [Field K] [Geo.Mixed] (X : SFTBranches (Sp K)) (s : K →+* ℂ)
  {E : CohomologicalSpectralSequenceNat MHSCat.{0} 1}
  [∀ n, Smooth (X.level n).π] [∀ n, IsProjective (X.level n).π]
  (e : ∀ n q : ℕ, (E.page 1).X (n, q) ≅ (X.geometricRow s q).term n)
  (comm : ∀ n, (E.page 1).d (n, 0) (n + 1, 0) =
    (e n 0).hom ≫ (X.geometricRow s 0).cochains.d n (n + 1) ≫ (e (n + 1) 0).inv)

include X s e in
/-- No hypothesis about the differential is needed for degeneration. -/
example : DegeneratesAt E 2 := X.degenerates s e

include X s e comm in
/-- The augmentation term corresponds to compact-support degree zero. -/
example (Y : MHSCat.{0}) (A : Abutment E 0 Y) :
    Nonempty (reducedCohomology (X.an (Sp.pt s)).components.chains (-1) le_rfl ≃ₗ[ℚ]
      Y.str.W 0) :=
  ⟨X.weightZeroEquiv s e comm A⟩

end BoundarySchemeComparison
