module

import StackMHS.Weights.ConvergenceCriterion
import StackMHS.Weights.ConvergenceCechPower
import StackMHS.Weights.ConvergenceCellSimplicialLow
import StackMHS.Weights.ConvergenceCellSimplicialTop
import StackMHS.Geometry.QuasiProjectiveCoproduct

/-! Re-run with `lake env lean tests/ConvergenceCell.lean`. -/

set_option linter.concreteInstances false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite
open OAI.NumberTheory.Transcendence StackMHS StackMHS.Weights
open StackMHS.Weights.CellTower

#check @octahedral
#check @CellTower.spectralObject
#print Supported
#print StartsAcyclic
#check @CellTower.abutment
#check @CellTower.weightZeroEquiv
#check @CellTower.weight_eq_ker
#print axioms CellTower.octahedral
#print axioms CellTower.connecting_naturality
#print axioms CellTower.intervalLES
#print axioms CellTower.δ_map
#print axioms CellTower.spectralObject
#print axioms CellTower.spectralObjectFunctor
#print axioms CellTower.firstPageIso
#print axioms CellTower.firstPage_d
#print axioms CellTower.isIso_totalMap
#print axioms CellTower.abutment
#print axioms CellTower.degenerates
#print axioms CellTower.weightZeroEquiv
#print axioms CellTower.grWeightIso
#print axioms CellTower.ker_restrict
#print axioms CellTower.weight_eq_ker

noncomputable section

variable {K : Type} [Field K] (s : K →+* ℂ)

/-- A one-interval diagram beginning with the empty cell. -/
def oneInterval (X : Cell (SchFT K)) : Fin 2 ⥤ (Cell (SchFT K))ᵒᵖ :=
  mk₁ (0 : Cell.empty _ ⟶ X).op

theorem oneInterval_acyclic (X : Cell (SchFT K)) :
    StartsAcyclic s (oneInterval X) := startsAcyclic_of_empty _ _ rfl

variable [Geo.Mixed]

example (X : Cell (SchFT K)) :
    IsIso (totalMap s (oneInterval X) 0) := isIso_totalMap _ _ (oneInterval_acyclic s X) _

example (X : Cell (SchFT K)) (hs : Supported s (oneInterval X)) :
    Abutment (CellTower.sequence s (oneInterval X) hs) 1 (MHSCat.of (Betti.cellMHS X s 1)) :=
  CellTower.abutment _ _ hs (oneInterval_acyclic s X) _

variable (T : Fin 4 ⥤ (Cell (SchFT K))ᵒᵖ)
  (hs : Supported s T) (ha : StartsAcyclic s T)
  (hp : ∀ p q : ℕ, p < 3 → (Betti.cellMHS (graded T p) s ((p : ℤ) + q)).IsPure q)

include hs ha hp in
example :
    (last T).W s ℚ 2 1 =
      LinearMap.ker (Cell.pullB (Sp.pt s) ℚ 2 (transition T (FiniteTower.lower 2))) :=
  weight_eq_ker s T hs ha hp 2 1

example :
    ((CellTower.sequence s T hs).page 1).homology (2, 0) ≅
      (MHSCat.weight 0).obj (MHSCat.of (Betti.cellMHS (last T) s 2)) :=
  CellTower.weightZeroIso s T hs ha hp 2

#check @Betti.cellShiftIso
#check @SimplicialTower.qiso_pieceProjection
#check @SimplicialTower.supported
#check @SimplicialTower.firstPageIso
#check @SimplicialTower.firstPage_d
#check @SimplicialTower.abutment
#check @SimplicialTower.rowGrWeightIso
#check @SimplicialTower.rowWeightZeroEquiv
#print axioms Betti.complexifyHB_shiftB
#print axioms Betti.cellShiftNatIso
#print axioms SimplicialTower.towerFunctor
#print axioms SimplicialTower.shortExact
#print axioms SimplicialTower.qiso_pieceProjection
#print axioms SimplicialTower.connecting_piece
#print axioms SimplicialTower.supported
#print axioms SimplicialTower.startsAcyclic
#print axioms SimplicialTower.firstPageIso
#print axioms SimplicialTower.abutment
#print axioms SimplicialTower.degenerates
#print axioms SimplicialTower.row_d
#print axioms SimplicialTower.firstPage_d
#print axioms SimplicialTower.rowHomologyIso
#print axioms SimplicialTower.rowGrWeightIso
#print axioms SimplicialTower.rowWeightZeroEquiv

section Simplicial

open scoped Simplicial

variable (Y : SimplicialObject (SchFT K))
  (sm : ∀ p : ℕ, p ≤ 3 → Smooth (Y _⦋p⦌).π)
  (pr : ∀ p : ℕ, p ≤ 3 → IsProjective (Y _⦋p⦌).π)

example (q : ℕ) :
    (SimplicialTower.row s Y q).d 0 1 =
      (Betti.schemeFunctor s q).map (Y.δ (0 : Fin 2)).op -
      (Betti.schemeFunctor s q).map (Y.δ (1 : Fin 2)).op := by
  refine (SimplicialTower.row_d s Y 0 q).trans ?_
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • (Betti.schemeFunctor s q).map (Y.δ i).op) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
    pow_one, neg_one_smul, sub_eq_add_neg]

example : Abutment (SimplicialTower.sequence s Y 3) 2
    (MHSCat.of (Betti.simplicialMHS s 2 Y)) := SimplicialTower.abutment _ _ (by decide)

example : (SimplicialTower.row s Y 1).homology 1 ≅
    (MHSCat.grWeight 1).obj (MHSCat.of (Betti.simplicialMHS s 2 Y)) :=
  SimplicialTower.rowGrWeightIso s Y sm pr (n := 2) (by decide) 1 (by decide)

example : (SimplicialTower.row s Y 0).homology 2 ≅
    (MHSCat.weight 0).obj (MHSCat.of (Betti.simplicialMHS s 2 Y)) :=
  SimplicialTower.rowWeightZeroIso s Y sm pr (n := 2) (by decide)

variable (qp : ∀ p : ℕ, p ≤ 3 → IsQuasiProjective (Y _⦋p⦌).π)

example : (SimplicialTower.row s Y 0).homology 2 ≅
    (MHSCat.weight 0).obj (MHSCat.of (Betti.simplicialMHS s 2 Y)) :=
  SimplicialTower.smoothRowWeightZeroIso s Y sm qp (n := 2) (by decide)

include sm qp in
example :
    ((mapPages (MHSCat.weight 0) (SimplicialTower.sequence s Y 3)).page 2).d (0, 1) (2, 0) = 0 :=
  SimplicialTower.weightZero_degeneration s Y sm qp 2 le_rfl _ _

example : (SimplicialTower.componentCochains (Sp.pt s) Y).homology 2 ≃ₗ[ℚ]
    (Betti.simplicialMHS s 2 Y).W 0 :=
  SimplicialTower.componentWeightZeroEquiv s Y sm qp (n := 2) (by decide)

example (a : ZerothHomotopy ((Y _⦋0⦌).pt (Sp.pt s)) → ℚ)
    (x : ZerothHomotopy ((Y _⦋1⦌).pt (Sp.pt s))) :
    (((SimplicialTower.componentCochains (Sp.pt s) Y).d 0 1).hom a :
      ZerothHomotopy ((Y _⦋1⦌).pt (Sp.pt s)) → ℚ) x =
      a (SimplicialTower.componentMap (Sp.pt s) (Y.δ (0 : Fin 2)) x) -
      a (SimplicialTower.componentMap (Sp.pt s) (Y.δ (1 : Fin 2)) x) := by
  refine (SimplicialTower.componentCochains_d_apply (Sp.pt s) Y 0 a x).trans ?_
  change (∑ i : Fin 2, (-1 : ℤ) ^ i.val • a (SimplicialTower.componentMap
    (Sp.pt s) (Y.δ i) x)) = _
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
    pow_one, neg_one_smul, sub_eq_add_neg]

end Simplicial

#check @SimplicialTower.componentWeightZeroEquiv
#check @SimplicialTower.componentIso_naturality
#print axioms SimplicialTower.componentValues_pull
#print axioms SimplicialTower.componentCochains_d_apply
#print axioms SimplicialTower.componentPull_apply
#print axioms SimplicialTower.componentIso_naturality
#print axioms SimplicialTower.componentWeightZeroEquiv

#check @Abutment.bottomIso
#check @Abutment.bottomWeightZeroEquiv
#check @SimplicialTower.smoothRowWeightZeroEquiv
#print PureBottom
#print PositiveHigherRows
#print axioms isZero_page
#print axioms bottom_degeneration
#print axioms Abutment.bottomIso_naturality
#print axioms Abutment.bottomWeightZeroIso_naturality
#print axioms Abutment.bottomWeightZeroEquiv
#print axioms Abutment.bottom_weight_zero_below
#print axioms SimplicialTower.pureBottom
#print axioms SimplicialTower.positiveHigherRows
#print axioms SimplicialTower.weightZero_degeneration
#print axioms SimplicialTower.smoothRowWeightZeroEquiv

#check @CellTower.abutmentMap
#check @SimplicialTower.abutmentMap
#check @SimplicialTower.rowGrWeightIso_naturality
#check @SimplicialTower.componentWeightZeroEquiv_naturality
#check @SimplicialTower.bijective_iff_rows
#check @SimplicialTower.isIso_weightZero_iff_components
#print axioms CellTower.firstPageIso_naturality
#print axioms CellTower.abutmentMap
#print axioms SimplicialTower.columnProjection_naturality
#print axioms SimplicialTower.abutmentMap
#print axioms SimplicialTower.firstPageIso_naturality
#print axioms SimplicialTower.rowHomologyIso_naturality
#print axioms SimplicialTower.rowGrWeightIso_naturality
#print axioms SimplicialTower.rowWeightZeroIso_naturality
#print axioms SimplicialTower.componentWeightZeroEquiv_naturality
#print axioms SimplicialTower.isIso_componentPull_of_bijective
#print axioms Abutment.Hom.isIso_iff_diagonal
#print axioms SimplicialTower.bijective_iff_rows
#print axioms SimplicialTower.bijective_all_iff_rows
#print axioms SimplicialTower.isIso_weightZero_iff_components
#print axioms SimplicialTower.quasiIso_components_of_bijective
#print axioms CechPower.isPullback_succ
#print axioms CechPower.smooth
#print axioms CechPower.quasiProjective
#print axioms CechPower.projective

section Comparison

open scoped Simplicial
open SimplicialTower

variable {X Y : SimplicialObject (SchFT K)} (f : X ⟶ Y)
  (sm : ∀ p : ℕ, p ≤ 3 → Smooth (Y _⦋p⦌).π)
  (sm' : ∀ p : ℕ, p ≤ 3 → Smooth (X _⦋p⦌).π)
  (pr : ∀ p : ℕ, p ≤ 3 → IsProjective (Y _⦋p⦌).π)
  (pr' : ∀ p : ℕ, p ≤ 3 → IsProjective (X _⦋p⦌).π)

include sm sm' pr pr' in
example :
    Function.Bijective (Descent.SimplicialBetti.pullB (Sp.pt s) ℚ 2 f) ↔
      ∀ q : ℕ, q ≤ 2 → QuasiIsoAt (rowPull s Y q f) (2 - q) :=
  bijective_iff_rows s f sm sm' pr pr' (n := 2) (by decide)

example (x : (componentCochains (Sp.pt s) Y).homology 2)
    (qp : ∀ p : ℕ, p ≤ 3 → IsQuasiProjective (Y _⦋p⦌).π)
    (qp' : ∀ p : ℕ, p ≤ 3 → IsQuasiProjective (X _⦋p⦌).π) :
    componentWeightZeroEquiv s X sm' qp' (n := 2) (by decide)
      (HomologicalComplex.homologyMap (componentPull (Sp.pt s) f) 2 x) =
      (Betti.simplicialPull s 2 f).weightMap 0
        (componentWeightZeroEquiv s Y sm qp (n := 2) (by decide) x) :=
  componentWeightZeroEquiv_naturality s f sm sm' qp qp' (n := 2) (by decide) x

end Comparison

section Low

open scoped Simplicial
open SimplicialTower

variable (Y : SimplicialObject (SchFT K))
  (sm : ∀ p : ℕ, p ≤ 3 → Smooth (Y _⦋p⦌).π)
  (qp : ∀ p : ℕ, p ≤ 3 → IsQuasiProjective (Y _⦋p⦌).π)

include sm qp in
example : (Betti.simplicialMHS s 2 Y).W 0 = LinearMap.ker (restriction s Y 2 0) :=
  weightZero_eq_ker s Y sm qp (n := 2) (by decide)

include sm qp in
example : (Betti.simplicialMHS s 2 Y).W 1 ≤ LinearMap.ker (restriction s Y 2 1) ∧
    LinearMap.ker (restriction s Y 2 1) ≤ (Betti.simplicialMHS s 2 Y).W 2 :=
  ker_restriction_bounds s Y sm qp (n := 2) (by decide) (k := 1) (by decide)

include sm qp in
example : DegeneratesAt (mapPages (MHSCat.weight 1) (sequence s Y 3)) 2 :=
  weight_degeneration s Y sm qp 1

include sm qp in
example : DegeneratesAt (mapPages (MHSCat.grWeight 3) (sequence s Y 3)) 3 :=
  grWeight_degeneration s Y sm qp 3

example : (gradedRow s Y 1 1).homology 1 ≅
    (MHSCat.grWeight 1).obj (MHSCat.of (Betti.simplicialMHS s 2 Y)) :=
  lowGrWeightIso s Y sm qp (n := 2) (by decide) 1 le_rfl (by decide)

example : (weightOneSequence s Y sm qp (n := 1) (by decide) le_rfl).ShortExact :=
  weightOneSequence_shortExact s Y sm qp (by decide) le_rfl

#check @SimplicialTower.ker_restriction_bounds
#check @SimplicialTower.grWeight_degeneration
#check @SimplicialTower.lowGrWeightIso
#check @SimplicialTower.weightOneSequencePull
#print axioms RowsBetween.degenerates
#print axioms Abutment.singleRowIso_naturality
#print axioms RowBounds.d_eq_zero
#print axioms RowBounds.grWeight_degenerates
#print axioms RowBounds.weight_degenerates
#print axioms Abutment.total_bounds
#print axioms Abutment.weightZero_eq_range
#print axioms Abutment.lowGrWeightIso_naturality
#print axioms CellTower.ker_restrict_bounds
#print axioms SimplicialTower.page_bounds
#print axioms SimplicialTower.restriction_naturality
#print axioms SimplicialTower.ker_restriction_bounds
#print axioms SimplicialTower.weightZero_eq_ker
#print axioms SimplicialTower.gradedRow_d
#print axioms SimplicialTower.lowGrWeightIso
#print axioms SimplicialTower.lowGrWeightIso_naturality
#print axioms SimplicialTower.isZero_grWeightOne_zero
#print axioms SimplicialTower.weightOneSequence_shortExact
#print axioms SimplicialTower.weightOneSequencePull

end Low

section Top

open scoped Simplicial
open SimplicialTower

variable (Y : SimplicialObject (SchFT K))

example :
    (MHSCat.grWeight 0).obj (MHSCat.of (Betti.simplicialMHS s 0 Y)) ≅
      equalizer (gradedFace s Y 0 0 0) (gradedFace s Y 0 0 1) :=
  topGrWeightIso s Y 0 0 (by decide)

example :
    (MHSCat.grWeight 1).obj (MHSCat.of (Betti.simplicialMHS s 1 Y)) ≅
      equalizer (gradedFace s Y 1 1 0) (gradedFace s Y 1 1 1) :=
  topGrWeightIso s Y 1 1 (by decide)

example :
    (MHSCat.grWeight 4).obj (MHSCat.of (Betti.simplicialMHS s 2 Y)) ≅
      equalizer (gradedFace s Y 2 4 0) (gradedFace s Y 2 4 1) :=
  topGrWeightIso s Y 2 4 (by decide)

example :
    IsLimit (Fork.ofι (gradedEdge s Y 3 5) (gradedEdge_condition s Y 3 5 (by decide))) :=
  gradedEdgeIsLimit s Y 3 5 (by decide)

#check @SimplicialTower.gradedEdgeIsLimit
#check @SimplicialTower.topGrWeightIso
#check @SFTSum.isQuasiProjective_iff
#print axioms SimplicialTower.isZero_grWeight_piece
#print axioms SimplicialTower.isIso_gradedRestriction
#print axioms SimplicialTower.inCone_pieceProjection_zero
#print axioms SimplicialTower.delta_first
#print axioms SimplicialTower.gradedEdge_naturality
#print axioms SimplicialTower.gradedEdge_exact
#print axioms SimplicialTower.gradedEdgeIsLimit
#print axioms SimplicialTower.topGrWeightIso
#print axioms SimplicialTower.topGrWeightIso_hom_ι
#print axioms SFTSum.quasiProjective
#print axioms SFTSum.projective

end Top
