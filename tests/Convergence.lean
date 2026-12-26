import StackMHS.Weights.ConvergenceWeight
import StackMHS.Weights.ConvergenceCochainMap
import Mathlib.Algebra.Homology.SingleHomology

/-! Re-run with `lake env lean tests/Convergence.lean`. -/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open StackMHS StackMHS.Weights StackMHS.Weights.FiniteTower

#print NonnegativeRows
#check @firstPageIso
#check @firstPage_d
#check @abutment
#check @FiniteTower.weightZeroIso
#print axioms FiniteTower.sequence
#print axioms firstPage_d
#print axioms pureRows
#print axioms stepSequence_shortExact
#print axioms isZero_tail
#print axioms bot_step
#print axioms top_step
#print axioms lateTermIso
#print axioms quotientIso
#print axioms abutment
#print axioms degenerates
#print axioms FiniteTower.weightZeroIso
#print axioms FiniteTower.grWeightIso

#check @SpectralMap.sequence
#check @FiniteTower.abutmentMap
#check @CochainFiltration.abutmentMap
#print axioms SpectralMap.term_d
#print axioms SpectralMap.sequence
#print axioms SpectralMap.sequence_id
#print axioms SpectralMap.sequence_comp
#print axioms SpectralMap.firstPage
#print axioms FiniteTower.filteredMap
#print axioms FiniteTower.projection_naturality
#print axioms FiniteTower.abutmentMap
#print axioms CochainFiltration.firstPageIso_naturality
#print axioms CochainFiltration.totalIso_naturality
#print axioms CochainFiltration.abutmentMap

noncomputable section

universe u

example : cut 4 (-1) = ⊤ ∧ cut 4 0 = ⊤ ∧ (cut 4 2).val = 2 ∧ cut 4 5 = ⊥ := by decide

example : rowCut 4 2 0 = cut 4 3 ∧ rowCut 4 2 1 = cut 4 2 ∧ rowCut 4 2 3 = ⊤ := by decide

section

variable {C : Type*} [Category* C] [Abelian C] {l : ℕ}
  (X : SpectralObject C (Fin (l + 1))) [NonnegativeRows X]

example (Y : SpectralObject C (Fin (l + 1))) [NonnegativeRows Y] (φ : X ⟶ Y) :
    ((sequenceMap φ).hom 1).f (2, 3) ≫ (firstPageIso Y (2, 3)).hom =
      (firstPageIso X (2, 3)).hom ≫ (φ.hom 5).app
        (CategoryTheory.ComposableArrows.mk₁ (columnArrow l 2)) :=
  firstPageIso_naturality φ (2, 3)

example : ((FiniteTower.sequence X).page 1).X (2, 3) ≅ column X 2 5 :=
  firstPageIso X (2, 3)

example : IsZero (((FiniteTower.sequence X).page 1).X (l, 0)) :=
  (isZero_column_of_ge X le_rfl _).of_iso (firstPageIso X (l, 0))

example : IsZero (step X 3 0) := bot_step X 3

example : IsIso (stepι X 3 4) := top_step X 3

example : Abutment (FiniteTower.sequence X) 3 (total X 3) := abutment X 3

end

section

variable {l : ℕ} (Y : SpectralObject MHSCat.{u} (Fin (l + 1))) [NonnegativeRows Y]
  (h : ∀ p q : ℕ, p < l → (column Y p ((p : ℤ) + q)).str.IsPure q)

include h in
example : ((FiniteTower.sequence Y).page 2).d (0, 1) (2, 0) = 0 :=
  degenerates Y h 2 le_rfl _ _

example : ((FiniteTower.sequence Y).page 1).homology (3, 0) ≅ (MHSCat.weight 0).obj (total Y 3) :=
  FiniteTower.weightZeroIso Y h 3

example : ((FiniteTower.sequence Y).page 1).homology (1, 2) ≅ (MHSCat.grWeight 2).obj (total Y 3) :=
  FiniteTower.grWeightIso Y h 3 2 (by decide)

end

#check @CochainTower.spectralObject
#check @CochainFiltration.abutment
#check @CochainFiltration.weightZeroIso
#check @CochainFiltration.weight_eq_range
#print CochainFiltration.Supported
#print axioms CochainTower.intervalSequence_shortExact
#print axioms CochainTower.spectralObject
#print axioms CochainTower.spectralObjectMap_comp
#print axioms CochainFiltration.spectralObjectFunctor
#print axioms CochainFiltration.firstPage_d
#print axioms CochainFiltration.abutment
#print axioms CochainFiltration.weightZeroIso
#print axioms CochainFiltration.grWeightIso
#print axioms Abutment.stepWeightIso_hom_ι
#print axioms Abutment.weight_eq_range_ι
#print axioms CochainFiltration.toStep_ι
#print axioms CochainFiltration.weight_eq_range

section Single

open HomologicalComplex CochainFiltration ComposableArrows

/-- A genuine two-step filtration of the complex concentrated at degree zero. -/
def singleFiltered (X : MHSCat.{u}) :
    FilteredObject (CochainComplex MHSCat.{u} ℤ) (Fin 2) where
  X := (single _ _ 0).obj X
  filtration :=
    let z : HomologicalComplex.zero ⟶ (single _ (ComplexShape.up ℤ) 0).obj X := 0
    have : Mono z := ⟨fun _ _ _ => HomologicalComplex.isZero_zero.eq_of_tgt _ _⟩
    ⟨mk₁ (MonoOver.homMk (f := MonoOver.mk z) (g := MonoOver.mk (𝟙 _)) z
      (Category.comp_id z))⟩

variable (X : MHSCat.{u})

theorem singleBot : IsZero ((singleFiltered X).filtration.obj ⊥) := HomologicalComplex.isZero_zero

theorem singleTop : IsIso ((singleFiltered X).filtration.ι.app ⊤) :=
  inferInstanceAs (IsIso (𝟙 (singleFiltered X).X))

def grSingleIso : CochainFiltration.gr (singleFiltered X) 0 ≅ (singleFiltered X).X :=
  CochainFiltration.fullIso (singleFiltered X) (singleBot X) (singleTop X)

theorem singleSupported : Supported (singleFiltered X) := by
  intro p hp hp' m hm
  have : p = 0 := by omega
  subst p
  exact (isZero_single_obj_homology (ComplexShape.up ℤ) 0 X m (by omega)).of_iso
    ((homologyFunctor _ _ m).mapIso (grSingleIso X))

example : ((CochainFiltration.sequence (singleFiltered X) (singleSupported X)).page 1).X (0, 0) ≅ X :=
  CochainFiltration.firstPageIso _ _ 0 0 ≪≫
    (homologyFunctor _ _ (0 : ℤ)).mapIso (grSingleIso X) ≪≫
    singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X

example : Abutment (CochainFiltration.sequence (singleFiltered X) (singleSupported X)) 0 X :=
  (CochainFiltration.abutment _ (singleSupported X) (singleBot X) (singleTop X) 0).transport
    (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 X)

end Single
