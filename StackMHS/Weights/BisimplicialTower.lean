module

public import StackMHS.Weights.BisimplicialPiece
public import StackMHS.Weights.ConvergenceCellSimplicial
public import StackMHS.Hodge.Bisimplicial
public import StackMHS.Descent.BisimplicialStabilization

/-!
# The spectral sequence of a finite bisimplicial rectangle

Filter by the outer simplicial degree. Every column of E₁ agrees, through
degrees strictly below the inner cutoff, with the stable mixed Hodge structure
of the corresponding simplicial scheme. The abutment is the stable mixed
Hodge structure whenever the total degree is strictly below both cutoffs.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti StackMHS.Descent
open scoped Simplicial

namespace StackMHS.Weights.BisimplicialTower

open SimplicialTower (count_antitone count_cut count_next)
open FiniteTower

variable {l n : ℕ}

section Indexing

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  (F : D ⥤ Cell C) (X : SimplicialObject D) (P : Cᵒᵖ ⥤ Cx)

/-- Reindex the inclusion by the finite filtration indices. -/
def indexed {a b : ℕ} (h : a ≤ b) (p : ℕ) (ha : a = p) (hb : b = p + 1) :
    Cell.cone (inclusion F X h) ⟶ (F.obj (X _⦋p⦌)).shift (p : ℤ) := by
  subst a b
  exact column F X p

theorem qiso_indexed {a b : ℕ} (h : a ≤ b) (p : ℕ) (ha : a = p) (hb : b = p + 1) :
    (Cell.pull P (indexed F X h p ha hb)).Qiso := by
  subst a b
  exact qiso_column F P X p

theorem connecting_indexed {a b c : ℕ} (f : a ≤ b) (g : b ≤ c)
    (p q : ℕ) (ha : a = p) (hb : b = p + 1) (hc : c = p + 1 + 1)
    (x : ((F.obj (X _⦋p⦌)).coh P).H q) :
    CellTower.connecting (inclusion F X f) (inclusion F X g) P
      (show (p : ℤ) + q + 1 = (p + 1 : ℕ) + (q : ℤ) by omega)
      ((Cell.pull P (indexed F X f p ha hb)).H (p + q)
        (((F.obj (X _⦋p⦌)).HShift P rfl).symm x)) =
      (Cell.pull P (indexed F X g (p + 1) hb hc)).H ((p + 1 : ℕ) + (q : ℤ))
        (((F.obj (X _⦋p + 1⦌)).HShift P rfl).symm
          ((Cell.pull P (Totalization.evaluate F
            (SimplicialCell.boundary X (p + 1) p))).H q x)) := by
  subst a b c
  exact connecting_column F P X p rfl (by omega) x

end Indexing

section Rectangle

variable {C : Type*} [Category* C] (Y : SimplicialObject (SimplicialObject C)) (m : ℕ)

/-- Totalize the outer tower using the same inner cutoff m at every stage. -/
abbrev tower (l : ℕ) : Fin (l + 1) ⥤ (Cell C)ᵒᵖ :=
  SimplicialTower.tower l Y ⋙ (Totalization.functor (SimplicialCell.functor C m)).op

/-- Projection of the p-th cone to its shifted inner simplicial cell. -/
abbrev columnProjection (p : ℕ) (hp : p < l) :
    Cell.cone (CellTower.transition (tower Y m l) (columnArrow l p)) ⟶ (SimplicialCell.obj m (Y _⦋p⦌)).shift p :=
  indexed (SimplicialCell.functor C m) Y (count_antitone (leOfHom (columnArrow l p))) p
    (count_cut p hp.le) (count_next p hp)

theorem qiso_columnProjection (P : Cᵒᵖ ⥤ Cx) (p : ℕ) (hp : p < l) :
    (Cell.pull P (columnProjection Y m p hp)).Qiso :=
  qiso_indexed (SimplicialCell.functor C m) Y P _ p (count_cut p hp.le) (count_next p hp)

end Rectangle

variable {K : Type} [Field K] (s : K →+* ℂ)
  (Y : SimplicialObject (SimplicialObject (SchFT K))) (m : ℕ)

theorem column_isGE (p : ℕ) :
    (((SimplicialCell.obj m (Y _⦋p⦌)).shift p).coh (CellTower.cochains s)).IsGE p := by
  apply Cell.coh_isGE
  intro i j hj
  change j < (p : ℤ) - ((i.val : ℤ) + p) at hj
  exact SimplicialBetti.via_nonnegative (SFT.anFunctor (Sp.pt s)) ℚ (Y _⦋p⦌)
    i.val j (by omega)

theorem supported (l : ℕ) : CellTower.Supported s (tower Y m l) := by
  intro p hp hpl i hi
  lift p to ℕ using hp
  have h := qiso_columnProjection Y m (CellTower.cochains s) p (show p < l by omega) i
  let := column_isGE s Y m p i hi
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := h.2 x
  obtain ⟨b, rfl⟩ := h.2 y
  rw [Subsingleton.elim a b]

theorem startsAcyclic (l : ℕ) : CellTower.StartsAcyclic s (tower Y m l) := by
  intro i
  change Subsingleton ((Totalization.obj (SimplicialCell.functor _ m)
    ((SimplicialTower.tower l Y).obj ⊤).unop).HB (Sp.pt s) ℚ i)
  rw [SimplicialTower.first]
  let A := Totalization.obj (SimplicialCell.functor (SchFT K) m)
    (Cell.empty (SimplicialObject (SchFT K)))
  have := A.subsingleton_coh_E (P := CellTower.cochains s) (n := i)
    (fun j => Empty.elim j.1)
  exact inferInstanceAs (Subsingleton ((A.coh (CellTower.cochains s)).H i))

variable [Geo.Mixed]

/-- The actual map on the graded cone is an isomorphism by the cochain comparison. -/
def columnIso (p : ℕ) (hp : p < l) (i : ℤ) :
    MHSCat.of (cellMHS (CellTower.graded (tower Y m l) p) s i) ≅
      MHSCat.of (cellMHS ((SimplicialCell.obj m (Y _⦋p⦌)).shift p) s i) :=
  let f := MHSCat.ofHom (cellPull s i (columnProjection Y m p hp))
  have := MHSCat.isIso_of_bijective f
    (qiso_columnProjection Y m (CellTower.cochains s) p hp i)
  (asIso f).symm

def levelIso (p : ℕ) (hp : p < l) (q : ℕ) :
    MHSCat.of (cellMHS (CellTower.graded (tower Y m l) p) s ((p : ℤ) + q)) ≅
      (truncatedFunctor s q m).obj (op (Y _⦋p⦌)) :=
  columnIso s Y m p hp (p + q) ≪≫ cellShiftIso s _ rfl

/-- A finite spectral sequence in the category of mixed Hodge structures. -/
abbrev sequence (l : ℕ) : CohomologicalSpectralSequenceNat MHSCat.{0} 1 :=
  CellTower.sequence s (tower Y m (l + 1)) (supported s Y m _)

/-- First page without the inner stability condition. -/
def firstTruncated (p q : ℕ) (hp : p ≤ l) :
    ((sequence s Y m l).page 1).X (p, q) ≅ (truncatedFunctor s q m).obj (op (Y _⦋p⦌)) :=
  CellTower.firstPageIso _ _ _ p q ≪≫ levelIso s Y m p (Nat.lt_succ_of_le hp) q

/-- E₁ uses stable row cohomology strictly below the inner cutoff. -/
def firstPageIso (p q : ℕ) (hp : p ≤ l) (hq : q < m) :
    ((sequence s Y m l).page 1).X (p, q) ≅ (simplicialFunctor s q).obj (op (Y _⦋p⦌)) :=
  firstTruncated s Y m p q hp ≪≫ (truncationIso s q (by omega)).app (op (Y _⦋p⦌))

/-- Enlarging either cutoff preserves the stable MHS by strictness. -/
def rectangleIso (hl : n < l) (hm : n < m) :
    MHSCat.of (cellMHS (Bisimplicial.obj l m Y) s n) ≅ (bisimplicialFunctor s n).obj (op Y) :=
  let a := SimplicialCell.stableLevel_le.mpr
    (show (n : ℤ) < (l : ℤ) + 0 by omega)
  let b := SimplicialCell.stableLevel_le.mpr
    (show (n : ℤ) < (m : ℤ) + 0 by omega)
  let f : MHSCat.of (cellMHS (Bisimplicial.obj l m Y) s n) ⟶
      (bisimplicialFunctor s n).obj (op Y) := MHSCat.ofHom (cellPull s n (Bisimplicial.incl Y a b))
  have := MHSCat.isIso_of_bijective f
    (Bisimplicial.compareS (SFT.anFunctor (Sp.pt s)) ℚ Y
      (show (n : ℤ) < l by omega) (show (n : ℤ) < m by omega)).bijective
  asIso f

/-- Abutment to actual stable bisimplicial cohomology. -/
def abutment (hl : n < l) (hm : n < m) :
    Abutment (sequence s Y m l) n ((bisimplicialFunctor s n).obj (op Y)) :=
  (CellTower.abutment s (tower Y m (l + 1)) (supported s Y m _)
    (startsAcyclic s Y m _) n).transport (rectangleIso s Y m hl hm)

end StackMHS.Weights.BisimplicialTower
