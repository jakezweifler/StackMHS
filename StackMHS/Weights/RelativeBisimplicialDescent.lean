module

public import StackMHS.Weights.RelativeBisimplicialTower
public import StackMHS.Hodge.SimplicialPair
public import StackMHS.Boundary.FiniteClosedDescentMHS

/-!
# Abutment to the actual relative Betti mixed Hodge structure

The finite resolution maps to the same finite truncation of the pair.
In any fixed degree the two absolute comparisons on the divisor in
adjacent degrees suffice for descent on the cones. Signed transpose and
the finite unramified Čech comparison supply these comparisons.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.Descent
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

namespace StackMHS.Weights.RelativeBisimplicial

variable {K : Type} [Field K] (s : K →+* ℂ)
  (A : SimplicialObject (SimplicialObject.Augmented (SchFT K)))
  {X : SimplicialObject (SchFT K)} (u : A ⋙ point ⟶ X) (m l : ℕ)

/-- Map of arrows defining the actual comparison of relative cohomologies. -/
def comparePair :
    Arrow.mk (augment A u m l) ⟶ (SimplicialPair.truncate K m).obj (Arrow.mk u) :=
  Arrow.homMk' ((Bisimplicial.transpose l m (rows A)).hom ≫
    Bisimplicial.augmentation A m l) (𝟙 _) (by
      change _ ≫ SimplicialCell.map m u = augment A u m l ≫ 𝟙 _
      rw [Category.comp_id, augment]
      exact Category.assoc _ _ _)

variable (desc : ∀ i : ℕ, ∀ q : ℤ, Function.Bijective
  (SimplicialBetti.comparisonS (SFT.anFunctor (Sp.pt s)) ℚ q (A _⦋i⦌)))

include desc in
theorem comparison_left (i : ℤ) (hi : i < (l : ℤ)) :
    IsIso ((cellFunctor s i).map (comparePair A u m l).left.op) := by
  apply MHSCat.isIso_of_bijective
  let F := SFT.anFunctor (Sp.pt s)
  change Function.Bijective (Cell.pullS F ℚ i ((Bisimplicial.transpose l m (rows A)).hom ≫
    Bisimplicial.augmentation A m l))
  rw [Cell.pullS_comp]
  exact (Cell.pullS_bijective_of_isIso F ℚ i (Bisimplicial.transpose l m (rows A)).hom).comp
    (Bisimplicial.bijective_pullS_augmentation F ℚ i A hi fun j q _ _ => desc j.val q)

theorem comparison_right (i : ℤ) :
    IsIso ((cellFunctor s i).map (comparePair A u m l).right.op) := by
  change IsIso ((cellFunctor s i).map (𝟙 (op (SimplicialCell.obj m X))))
  infer_instance

variable {m l} {n : ℕ}

/-- Relative comparison induced by the augmentation, in MHSCat. -/
def coneComparison (hl : n < l) (hm : n < m) :
    MHSCat.of (cellMHS (Cell.cone (augment A u m l)) s n) ≅
      (SimplicialPair.cohomology s n).obj (op (Arrow.mk u)) :=
  have hi : IsIso ((Betti.Cone.cohomology s n).map (comparePair A u m l).op) :=
    Betti.Cone.isIso s n (comparePair A u m l)
      (comparison_right s A u m l _) (comparison_left s A u m l desc _ (by omega))
      (comparison_right s A u m l _) (comparison_left s A u m l desc _ (by omega))
  (asIso ((Betti.Cone.cohomology s n).map (comparePair A u m l).op)).symm ≪≫
    (SimplicialPair.stabilityIso s n (n := m) (by omega)).app (op (Arrow.mk u))

/-- The abutment for any rowwise cohomological descent diagram. -/
def abutment (hl : n < l) (hm : n < m) :
    Abutment (sequence s A u m l) n
      ((SimplicialPair.cohomology s n).obj (op (Arrow.mk u))) :=
  (coneAbutment s A u m l n).transport (coneComparison s A u desc hl hm)

section Finite

variable (p : SimplicialObject (Arrow (SchFT K)))
  [∀ i : ℕ, IsFinite (p _⦋i⦌).hom.hom] [∀ i : ℕ, Unramified (p _⦋i⦌).hom.hom]
  [∀ i : ℕ, Surjective (p _⦋i⦌).hom.hom] (v : p ⋙ Arrow.rightFunc ⟶ X)

/-- An actual finite unramified surjection resolves the simplicial pair. -/
def cechAbutment (hl : n < l) (hm : n < m) :
    Abutment (sequence s (p ⋙ SimplicialObject.augmentedCechNerve) v m l) n
      ((SimplicialPair.cohomology s n).obj (op (Arrow.mk v))) :=
  abutment s (p ⋙ SimplicialObject.augmentedCechNerve) v
    (fun i q => Boundary.FiniteClosedDescent.bijective_comparison (Sp.pt s) ℚ q (p _⦋i⦌))
    hl hm

end Finite

end StackMHS.Weights.RelativeBisimplicial
