import StackMHS.Boundary.PairComponents

/-! Check the comparison for actual relative cohomology and the signs on vertices. -/

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti

#check @TopBranches.ofMap
#check @TopBranches.zeroCohomology
#check @TopBranches.oneCohomology
#check @SmoothPair.delta_surjective
#check @SmoothPair.higher_bot
#check @SmoothPair.weightZeroEquiv
#check @SmoothPair.inclusion_range
#check @SmoothPair.reducedWeightZeroEquiv
#check @SmoothPair.comparison_surjective
#check @SmoothPair.comparison_ker
#check @SmoothPair.topWeightEquiv
#check @SmoothPair.comparison_vertexClass
#check @SmoothPair.component_balance
#check @SmoothPair.one_finrank
#check @SmoothPair.topWeight_finrank_one
#print axioms SmoothPair.zero_bot
#print axioms SmoothPair.zeroEmptyEquiv
#print axioms SmoothPair.component_balance
#print axioms SmoothPair.one_finrank
#print axioms SmoothPair.topWeight_finrank_one
#print axioms SmoothPair.topWeight_finrank_empty
#print axioms SmoothPair.topWeight_finrank_nonempty
#print axioms TopBranches.zeroCohomology
#print axioms TopBranches.oneCohomology_apply
#print axioms TopBranches.higher_homology_zero
#print axioms SmoothPair.finite_chains
#print axioms SmoothPair.relative_h0_pure
#print axioms SmoothPair.zeroEquiv
#print axioms SmoothPair.delta_ker
#print axioms SmoothPair.delta_surjective
#print axioms SmoothPair.oneEquiv_apply
#print axioms SmoothPair.higher_bot
#print axioms SmoothPair.weightZeroEquiv
#print axioms SmoothPair.inclusion_range
#print axioms SmoothPair.reducedWeightZeroEquiv
#print axioms SmoothPair.comparison_surjective
#print axioms SmoothPair.comparison_ker
#print axioms SmoothPair.topWeightEquiv
#print axioms SmoothPair.comparison_factorization
#print axioms SmoothPair.comparison_vertexClass

noncomputable section

namespace PairDiscrete

abbrev empty : C(Empty, Unit) := ⟨Empty.elim, continuous_of_discreteTopology⟩
abbrev pair : C(Bool, Unit) := ContinuousMap.const _ ()

example : (TopBranches.ofMap empty).components.Cell 1 ≃ ZerothHomotopy Empty :=
  TopBranches.vertices empty

example (x : Bool) :
    (TopBranches.ofMap pair).components.face 0 ((TopBranches.ofMap pair).component (n := 1) x) =
      (TopBranches.ofMap pair).component (n := 0) () :=
  TopBranches.vertex_face pair x

/-- The constant function on a pair is zero in the reduced group. -/
example : TopBranches.oneπ pair (constClass Bool (1 : ℚ)) = 0 := by
  rw [← LinearMap.mem_ker, TopBranches.oneπ_ker]
  exact ⟨constClass Unit 1, pullH_constClass _ _ _⟩

/-- The function distinguishing the two components survives. -/
theorem nonzero_reduced_class : ∃ a : cohom ℚ Bool 0, TopBranches.oneπ pair a ≠ 0 := by
  obtain ⟨a, ha⟩ := exists_value (fun x : Bool => if x then (1 : ℚ) else 0) (by
    intro x y h
    obtain ⟨p⟩ := h
    have hxy : x = y := by simpa using p.continuous.isConst_of_preconnectedSpace 0 1
    rw [hxy])
  refine ⟨a, fun h => ?_⟩
  rw [← LinearMap.mem_ker, TopBranches.oneπ_ker] at h
  obtain ⟨b, rfl⟩ := h
  have ht := ha true
  have hf := ha false
  rw [pullH_apply, value_pull] at ht hf
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (ht.symm.trans hf)

#print axioms nonzero_reduced_class

end PairDiscrete

set_option linter.concreteInstances false

namespace PairScheme

open StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) {D X : SchFT K} (u : D ⟶ X)
  [Smooth X.π] [IsQuasiProjective X.π] [Smooth D.π] [IsQuasiProjective D.π]

/-- The shifted interpretation for the empty-face degree. -/
example : reducedCohomology (SmoothPair.branches s u).chains (-1) le_rfl ≃ₗ[ℚ]
    (relativeMHS s 0 u).W 0 :=
  SmoothPair.reducedWeightZeroEquiv s u (-1) le_rfl

/-- Relative degree two has no weight-zero contribution. -/
example : (relativeMHS s 2 u).W 0 = ⊥ :=
  SmoothPair.higher_bot s u 2 le_rfl

omit [Smooth D.π] [IsQuasiProjective D.π] in
/-- Two components contribute one weight-zero relative class. -/
example [PathConnectedSpace (X.pt (Sp.pt s))]
    (h : Nat.card (ZerothHomotopy (D.pt (Sp.pt s))) = 2) :
    Module.finrank ℚ ((relativeMHS s 1 u).W 0) = 1 := by
  rw [SmoothPair.one_finrank, h]

end PairScheme
