module

public import StackMHS.Weights.ConvergenceMap
public import StackMHS.Weights.ConvergenceWeight

/-!
# Functorial convergence for a finite filtered cochain complex

A filtered cochain map acts on the abutment by its usual map on cohomology.
On E₁ it acts by the cohomology maps of the associated graded complexes.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows

namespace StackMHS.Weights.CochainFiltration

open FiniteTower

variable {C : Type*} [Category* C] [Abelian C] {l : ℕ}
  {A B : FilteredObject (CochainComplex C ℤ) (Fin (l + 1))} (f : A ⟶ B)
  (hs : Supported A) (hs' : Supported B)

/-- The map of associated graded complexes in column p. -/
abbrev grMap (p : ℤ) : gr A p ⟶ gr B p :=
  (CochainTower.intervalMap f.natTrans).app (mk₁ (columnArrow l p))

/-- The induced map on all pages. -/
abbrev sequenceMap : sequence A hs ⟶ sequence B hs' :=
  letI := nonnegativeRows A hs
  letI := nonnegativeRows B hs'
  FiniteTower.sequenceMap (spectralObjectFunctor.map f)

@[reassoc]
theorem firstPageIso_naturality (p q : ℕ) :
    ((sequenceMap f hs hs').hom 1).f (p, q) ≫ (firstPageIso B hs' p q).hom =
      (firstPageIso A hs p q).hom ≫ HomologicalComplex.homologyMap (grMap f p) (p + q) :=
  letI := nonnegativeRows A hs
  letI := nonnegativeRows B hs'
  FiniteTower.firstPageIso_naturality (spectralObjectFunctor.map f) (p, q)

variable (hb : IsZero (A.filtration.obj ⊥)) (ht : IsIso (A.filtration.ι.app ⊤))
  (hb' : IsZero (B.filtration.obj ⊥)) (ht' : IsIso (B.filtration.ι.app ⊤))

@[reassoc]
theorem fullIso_naturality :
    (CochainTower.intervalMap f.natTrans).app (mk₁ (lower ⊤)) ≫ (fullIso B hb' ht').hom =
      (fullIso A hb ht).hom ≫ f.hom := by
  apply (cancel_epi (cokernel.π (A.filtration.diagram.map (lower ⊤)))).mp
  erw [← Category.assoc, CochainTower.π_intervalMap f.natTrans (mk₁ (lower ⊤)),
    Category.assoc]
  exact (congrArg (f.natTrans.app ⊤ ≫ ·) (lowerπ_fullIso B hb' ht')).trans
    ((f.comm ⊤).trans (lowerπ_fullIso_assoc A hb ht f.hom).symm)

theorem totalIso_naturality (n : ℕ) :
    onTotal (spectralObjectFunctor.map f) n ≫ (totalIso B hb' ht' n).hom =
      (totalIso A hb ht n).hom ≫ HomologicalComplex.homologyMap f.hom (n : ℤ) :=
  let F := HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) (n : ℤ)
  (F.map_comp _ _).symm.trans ((congrArg F.map (fullIso_naturality f hb ht hb' ht')).trans
    (F.map_comp _ _))

/-- Convergence is functorial for all filtered maps with the indicated
support, zero step and exhaustive step, with no strictness assumption. -/
def abutmentMap (n : ℕ) : (abutment A hs hb ht n).Hom (abutment B hs' hb' ht' n) :=
  letI := nonnegativeRows A hs
  letI := nonnegativeRows B hs'
  (FiniteTower.abutmentMap (spectralObjectFunctor.map f) n).transport
    (totalIso A hb ht n) (totalIso B hb' ht' n)
    (HomologicalComplex.homologyMap f.hom (n : ℤ)) (totalIso_naturality f hb ht hb' ht' n)

end StackMHS.Weights.CochainFiltration
