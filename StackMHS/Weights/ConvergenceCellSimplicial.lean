module

public import StackMHS.Weights.SpectralObjectCellSimplicialPiece
public import StackMHS.Weights.ConvergenceCellWeight
public import StackMHS.Hodge.CellShift
public import StackMHS.Hodge.Simplicial

/-!
# The spectral sequence of a simplicial scheme in mixed Hodge structures

Let X be a simplicial separated finite-type scheme over a field embedded in ℂ.
Under the geometric opposition theorem `Geo.Mixed`, the finite tower through
simplicial degree l has E₁(p,q) ≅ Hᵠ(Xₚ) in columns 0 to l and abuts to the
stable simplicial cohomology Hⁿ(X) for each n < l. Thus l = n+1 suffices for
total degree n. Negative rows vanish by the grading on singular cochains.
No boundedness hypothesis on the entire simplicial object is required.

If those finitely many levels are smooth projective, purity on E₁ follows
from the geometric weight bounds. This identifies the intrinsic weights on
simplicial cohomology with the cohomology of the corresponding E₁ rows.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

variable {C : Type*} [Category* C] {l n : ℕ} (X : SimplicialObject C)

/-- Project the cone of a step to its top level, allowing a reindexing by
the clamped spectral-sequence column. -/
def indexedProjection {i j : ℕ} (h : i ≤ j) (p : ℕ) (hi : i = p) (hj : j = p + 1) :
    Cell.cone (inc X h) ⟶ layer X p := by
  subst i j
  exact pieceProjection X p

theorem qiso_indexedProjection (P : Cᵒᵖ ⥤ Cx)
    {i j : ℕ} (h : i ≤ j) (p : ℕ) (hi : i = p) (hj : j = p + 1) :
    (Cell.pull P (indexedProjection X h p hi hj)).Qiso := by
  subst i j
  exact qiso_pieceProjection P X p

theorem count_next (p : ℕ) (hp : p < l) :
    count (FiniteTower.cut l (p + 1)) = p + 1 := by
  simpa using count_cut (p + 1) hp

/-- The actual map from the p-th interval to its shifted singleton. -/
abbrev columnProjection (p : ℕ) (hp : p < l) :
    Cell.cone (CellTower.transition (tower l X) (FiniteTower.columnArrow l p)) ⟶ layer X p :=
  indexedProjection X (count_antitone (leOfHom (FiniteTower.columnArrow l p))) p
    (count_cut p hp.le) (count_next p hp)

theorem qiso_columnProjection (P : Cᵒᵖ ⥤ Cx) (p : ℕ) (hp : p < l) :
    (Cell.pull P (columnProjection X p hp)).Qiso :=
  qiso_indexedProjection X P _ p (count_cut p hp.le) (count_next p hp)

section Geometric

variable {K : Type} [Field K] (s : K →+* ℂ) (Y : SimplicialObject (SchFT K))

/-- The singular complexes of individual layers start in their column degree. -/
theorem layer_isGE (p : ℕ) : ((layer Y p).coh (CellTower.cochains s)).IsGE p := by
  apply Cell.coh_isGE
  intro i j hj
  change j < (p : ℤ) - (0 + p) at hj
  exact Descent.SimplicialBetti.via_nonnegative (SFT.anFunctor (Sp.pt s)) ℚ Y p j (by omega)

/-- The first-quadrant support is a theorem for simplicial Betti cohomology. -/
theorem supported (l : ℕ) : CellTower.Supported s (tower l Y) := by
  intro p hp hpl m hm
  lift p to ℕ using hp
  have h := qiso_columnProjection Y (CellTower.cochains s) p (show p < l by omega) m
  let := layer_isGE s Y p m hm
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := h.2 x
  obtain ⟨b, rfl⟩ := h.2 y
  rw [Subsingleton.elim a b]

theorem startsAcyclic (l : ℕ) : CellTower.StartsAcyclic s (tower l Y) :=
  CellTower.startsAcyclic_of_empty _ _ (first Y l)

variable [Geo.Mixed]

/-- Isomorphism from cohomology of the actual interval to that of its layer. -/
def layerIso (p : ℕ) (hp : p < l) (m : ℤ) :
    MHSCat.of (cellMHS (CellTower.graded (tower l Y) p) s m) ≅
      MHSCat.of (cellMHS (layer Y p) s m) :=
  let f := MHSCat.ofHom (cellPull s m (columnProjection Y p hp))
  have := MHSCat.isIso_of_bijective f (qiso_columnProjection Y (CellTower.cochains s) p hp m)
  (asIso f).symm

/-- Identification of the mixed Hodge structure on each graded cone with that
of the corresponding scheme in vertical degree q. -/
def levelIso (p : ℕ) (hp : p < l) (q : ℕ) :
    MHSCat.of (cellMHS (CellTower.graded (tower l Y) p) s ((p : ℤ) + q)) ≅
      MHSCat.of (cellMHS (Cell.single (Y _⦋p⦌)) s q) :=
  layerIso s Y p hp (p + q) ≪≫ cellShiftIso s _ rfl

/-- Spectral sequence of the truncation through degree l. -/
abbrev sequence (l : ℕ) : CohomologicalSpectralSequenceNat MHSCat.{0} 1 :=
  CellTower.sequence s (tower (l + 1) Y) (supported s Y _)

/-- For each retained level, E₁(p,q) ≅ Hᵠ(Xₚ) as mixed Hodge structures. -/
def firstPageIso (p q : ℕ) (hp : p ≤ l) :
    ((sequence s Y l).page 1).X (p, q) ≅ (schemeFunctor s q).obj (op (Y _⦋p⦌)) :=
  CellTower.firstPageIso _ _ _ p q ≪≫ levelIso s Y p (Nat.lt_succ_of_le hp) q

/-- In degrees n strictly below l, the spectral sequence abuts to the
stable simplicial cohomology object itself. -/
def abutment (h : n < l) :
    Abutment (sequence s Y l) n (MHSCat.of (simplicialMHS s n Y)) :=
  (CellTower.abutment s (tower (l + 1) Y) (supported s Y _) (startsAcyclic s Y _) n).transport
    ((truncationIso s n (n := l) (by omega)).app (op Y))

/-- Pure levels suffice for pure E₁ rows, including all the zero columns. -/
theorem pureRows (h : ∀ p q : ℕ, p ≤ l → (cellMHS (Cell.single (Y _⦋p⦌)) s q).IsPure q) :
    PureRows (sequence s Y l) :=
  CellTower.pureRows s (tower (l + 1) Y) (supported s Y _) fun p q hp =>
    MHSCat.isPure_of_iso (levelIso s Y p hp q).symm (h p q (Nat.le_of_lt_succ hp))

variable (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
  (pr : ∀ p : ℕ, p ≤ l → IsProjective (Y _⦋p⦌).π)

include sm pr in
theorem pureRows_of_smooth_projective : PureRows (sequence s Y l) := by
  apply pureRows
  intro p q hp
  have := sm p hp
  have := pr p hp
  exact smoothProjective_pure s q (Y _⦋p⦌)

include sm pr in
theorem degenerates : DegeneratesAt (sequence s Y l) 2 :=
  firstQuadrant_degeneration _ (pureRows_of_smooth_projective s Y sm pr)

/-- Weight zero of stable simplicial cohomology, from the bottom E₁ row. -/
def weightZeroIso (h : n < l) :
    ((sequence s Y l).page 1).homology (n, 0) ≅
      (MHSCat.weight 0).obj (MHSCat.of (simplicialMHS s n Y)) :=
  (abutment s Y h).weightZeroIso (pureRows_of_smooth_projective s Y sm pr)

/-- Identification of all weight graded pieces in the relevant range. -/
def grWeightIso (h : n < l) (q : ℕ) (hq : q ≤ n) :
    ((sequence s Y l).page 1).homology (diagonal n q) ≅
      (MHSCat.grWeight q).obj (MHSCat.of (simplicialMHS s n Y)) :=
  (abutment s Y h).grWeightIso (pureRows_of_smooth_projective s Y sm pr) q hq

end Geometric

end StackMHS.Weights.SimplicialTower
