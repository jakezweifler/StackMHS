import StackMHS.Hodge.BettiComparison

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped TensorProduct ComplexConjugate

namespace StackMHS.Betti

#check @complexifyHB
#check @complexifyHB_conj
#check @complexifyHB_δB
#check @ofOpposedHB
#print axioms complexifyHB
#print axioms complexifyHB_conj
#print axioms complexifyHB_subspace
#print axioms complexifyHB_pullB
#print axioms complexifyHB_along
#print axioms complexifyHB_δB
#print axioms ofOpposedHB

variable {S : Scheme.{0}} (s : S.pt ℂ) (X : Cell (SFT S)) (i : ℤ)

/-- The rational image is pointwise fixed under coefficient conjugation. -/
example (x : X.HB s ℚ i) :
    X.coeffB s i (starRingEnd ℂ) (X.castB s i ℚ ℂ x) = X.castB s i ℚ ℂ x := by
  simpa using (complexifyHB_conj X s i ((1 : ℂ) ⊗ₜ[ℚ] x)).symm

/-- The rational classes span complex Betti cohomology. -/
example :
    Submodule.span ℂ (X.castB s i ℚ ℂ '' (⊤ : Submodule ℚ (X.HB s ℚ i))) = ⊤ := by
  rw [← complexifyHB_subspace, Submodule.baseChange_top, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (complexifyHB X s i).surjective

end StackMHS.Betti
