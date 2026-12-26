module

public import StackMHS.Weights.ConvergenceMap
public import StackMHS.Weights.ConvergenceCell

/-!
# Functorial convergence for finite towers of cells

A map of contravariant diagrams acts by pullback on cohomology of the final
cell. Its map on E₁ comes from the induced maps of cone intervals.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti

namespace StackMHS.Weights.CellTower

open FiniteTower

variable {K : Type} [Field K] {l : ℕ} (s : K →+* ℂ)
  {T U : Fin (l + 1) ⥤ (Cell (SchFT K))ᵒᵖ} (α : T ⟶ U)

/-- The induced map of adjacent cone intervals, in the original category. -/
abbrev gradedMap (p : ℤ) : graded U p ⟶ graded T p :=
  ((intervalMap α).app (mk₁ (columnArrow l p))).unop

variable [Geo.Mixed] (hs : Supported s T) (hs' : Supported s U)

/-- All page maps of the tower morphism. -/
abbrev sequenceMap : sequence s T hs ⟶ sequence s U hs' :=
  letI := nonnegativeRows s T hs
  letI := nonnegativeRows s U hs'
  FiniteTower.sequenceMap (spectralObjectMap s α)

@[reassoc]
theorem firstPageIso_naturality (p q : ℕ) :
    ((sequenceMap s α hs hs').hom 1).f (p, q) ≫ (firstPageIso s U hs' p q).hom =
      (firstPageIso s T hs p q).hom ≫ MHSCat.ofHom (cellPull s (p + q) (gradedMap α p)) :=
  letI := nonnegativeRows s T hs
  letI := nonnegativeRows s U hs'
  FiniteTower.firstPageIso_naturality (spectralObjectMap s α) (p, q)

theorem totalMap_naturality (n : ℕ) :
    onTotal (spectralObjectMap s α) n ≫ totalMap s U n =
      totalMap s T n ≫ (cellFunctor s n).map (α.app ⊥) := by
  let F := cellFunctor s n
  change F.map ((intervalMap α).app (mk₁ (lower ⊤))) ≫
      F.map (Cell.inCone (transition U (lower ⊤))).op =
    F.map (Cell.inCone (transition T (lower ⊤))).op ≫ F.map (α.app ⊥)
  erw [← F.map_comp, ← F.map_comp]
  apply congrArg F.map
  apply Quiver.Hom.unop_inj
  exact Cell.inCone_coneMap _ _ _ _ (map_square α (lower ⊤))

/-- A natural transformation of cell diagrams gives a map of filtered
abutments compatible both with the pages and with the final cell. -/
def abutmentMap (ha : StartsAcyclic s T) (ha' : StartsAcyclic s U) (n : ℕ) :
    (abutment s T hs ha n).Hom (abutment s U hs' ha' n) :=
  letI := nonnegativeRows s T hs
  letI := nonnegativeRows s U hs'
  have := isIso_totalMap s T ha n
  have := isIso_totalMap s U ha' n
  (FiniteTower.abutmentMap (spectralObjectMap s α) n).transport
    (asIso (totalMap s T n)) (asIso (totalMap s U n))
    ((cellFunctor s n).map (α.app ⊥)) (totalMap_naturality s α n)

end StackMHS.Weights.CellTower
