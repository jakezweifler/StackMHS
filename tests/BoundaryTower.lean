import StackMHS.Boundary.TowerComparison

/-! Audit tower hypotheses and the one-column degree shift. -/

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Weights
open OAI.NumberTheory.Transcendence
open StackMHS.Boundary.BranchTower

#check @intervalPullback
#check @supported
#check @interval_pure
#check @BranchTower.degenerates
#check @BranchTower.abutment
#check @BranchTower.firstPage_d
#check @BranchTower.positiveHigherRows
#check @BranchTower.weightZeroEquiv
#check @BranchTower.comparison_surjective
#check @BranchTower.comparison_ker
#check @BranchTower.topWeightEquiv
#print axioms supported
#print axioms intervalHom_toLinearMap
#print axioms interval_pure
#print axioms BranchTower.degenerates
#print axioms BranchTower.abutment
#print axioms BranchTower.bottom_isZero
#print axioms BranchTower.bottomMap_bijective
#print axioms BranchTower.firstPageIso
#print axioms BranchTower.connecting_comm
#print axioms BranchTower.firstPage_d
#print axioms BranchTower.pureBottom
#print axioms BranchTower.positiveHigherRows
#print axioms BranchTower.dualIso
#print axioms BranchTower.weightZeroEquiv
#print axioms BranchTower.comparison_eval
#print axioms BranchTower.comparison_surjective
#print axioms BranchTower.comparison_ker
#print axioms BranchTower.topWeightEquiv
#print axioms BranchTower.comparison_factorization

set_option linter.concreteInstances false

namespace OneColumn

variable {K : Type} [Field K] [Geo.Mixed] (X : SFTBranches (Sp K)) (s : K →+* ℂ)
  (T : Fin (1 + 1) ⥤ (Cell (SchFT K))ᵒᵖ)
  (ι : ∀ p : ℕ, p < 1 → ((Cell.single (X.level p)).shift p ⟶ CellTower.graded T p))
  (hinj : ∀ (p : ℕ) (hp : p < 1) (q : ℤ),
    Function.Injective (intervalPullback X s T ι p hp q))
  (smooth : Smooth (X.level 0).π) (qp : IsQuasiProjective (X.level 0).π)
  (start : (T.obj ⊤).unop = Cell.empty _)
  (hrange : ∀ (p : ℕ) (hp : p < 1),
    LinearMap.range (intervalPullback X s T ι p hp 0) = (X.h0Row (Sp.pt s)).alternating p)
  (empty : IsEmpty ((X.level 1).pt (Sp.pt s)))

include hinj smooth qp start hrange empty in
/-- When the tower has just one interval, the connecting condition disappears. -/
example :
    Nonempty (reducedCohomology (X.an (Sp.pt s)).components.chains (-1) le_rfl ≃ₗ[ℚ]
      (lastCohomology s T 0).str.W 0) :=
  ⟨BranchTower.weightZeroEquiv X s T ι hinj
    (fun p hp => by
      have h : p = 0 := by omega
      rw [h]
      exact smooth)
    (fun p hp => by
      have h : p = 0 := by omega
      rw [h]
      exact qp)
    start hrange empty (fun p hp => by omega) (-1) le_rfl⟩

end OneColumn
