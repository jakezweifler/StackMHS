module

public import StackMHS.Weights.RelativeBisimplicialDifferential
public import StackMHS.Weights.BisimplicialTower
public import StackMHS.Geometry.Mixed

/-!
# The augmented bisimplicial spectral sequence in mixed Hodge structures

The filtration is by arity, with the ambient simplicial scheme in arity
zero. For a resolution retained through degree l, the columns run from 0
through l+1. Inner cohomology is stable below the cutoff m.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.Descent
open SimplicialObject.Augmented (point)
open scoped Simplicial

namespace StackMHS.Weights.RelativeBisimplicial

open FiniteTower
open SimplicialTower (count_antitone count_cut count_next)

variable {l : ℕ}

section Indexing

variable {C : Type*} [Category* C]
  (A : SimplicialObject (SimplicialObject.Augmented C))
  {X : SimplicialObject C} (u : A ⋙ point ⟶ X) (m : ℕ)

/-- Projection to the newly added layer at arbitrary tower indices. -/
def indexed {a b : ℕ} (h : a ≤ b) (p : ℕ) (ha : a = p) (hb : b = p + 1) :
    Cell.cone (inc A u m h) ⟶ layer A m X p := by
  subst a b
  exact piece A u m p

abbrev projection (p : ℕ) (hp : p < l) :
    Cell.cone (CellTower.transition (tower A u m l) (columnArrow l p)) ⟶ layer A m X p :=
  indexed A u m (count_antitone (leOfHom (columnArrow l p))) p (count_cut p hp.le)
    (count_next p hp)

variable (P : Cᵒᵖ ⥤ Cx)

theorem qiso_indexed {a b : ℕ} (h : a ≤ b) (p : ℕ) (ha : a = p) (hb : b = p + 1) :
    (Cell.pull P (indexed A u m h p ha hb)).Qiso := by
  subst a b
  exact qiso_piece A u m P p

theorem qiso_projection (p : ℕ) (hp : p < l) :
    (Cell.pull P (projection A u m p hp)).Qiso :=
  qiso_indexed A u m P _ p (count_cut p hp.le) (count_next p hp)

theorem connecting_indexed {a b c : ℕ} (f : a ≤ b) (g : b ≤ c)
    (p q : ℕ) (ha : a = p) (hb : b = p + 1) (hc : c = p + 1 + 1)
    (x : ((entry A m X p).coh P).H q) :
    CellTower.connecting (inc A u m f) (inc A u m g) P
      (show (p : ℤ) + q + 1 = (p + 1 : ℕ) + (q : ℤ) by omega)
      ((Cell.pull P (indexed A u m f p ha hb)).H (p + q) (back A m P X p rfl x)) =
      (Cell.pull P (indexed A u m g (p + 1) hb hc)).H ((p + 1 : ℕ) + (q : ℤ))
        (back A m P X (p + 1) rfl ((Cell.pull P (boundary A u m p)).H q x)) := by
  subst a b c
  exact connecting A u m P p rfl (by omega) x

end Indexing

variable {K : Type} [Field K] (s : K →+* ℂ)
  (A : SimplicialObject (SimplicialObject.Augmented (SchFT K)))
  {X : SimplicialObject (SchFT K)} (u : A ⋙ point ⟶ X) (m : ℕ)

theorem layer_isGE (X : SimplicialObject (SchFT K)) (p : ℕ) :
    ((layer A m X p).coh (CellTower.cochains s)).IsGE p := by
  cases p with
  | zero => exact SimplicialBetti.CS_nonnegative (SFT.anFunctor (Sp.pt s)) ℚ X m
  | succ p =>
    change ((positive A m p).coh (CellTower.cochains s)).IsGE _
    apply Cell.coh_isGE
    intro i j hj
    change j < ((p + 1 : ℕ) : ℤ) - ((i.val : ℤ) + p + 1) at hj
    exact SimplicialBetti.via_nonnegative (SFT.anFunctor (Sp.pt s)) ℚ ((rows A) _⦋p⦌)
      i.val j (by omega)

theorem supported (l : ℕ) : CellTower.Supported s (tower A u m l) := by
  intro p hp hpl i hi
  lift p to ℕ using hp
  have h := qiso_projection A u m (CellTower.cochains s) p (show p < l by omega) i
  let := layer_isGE s A m X p i hi
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := h.2 x
  obtain ⟨b, rfl⟩ := h.2 y
  rw [Subsingleton.elim a b]

/-- A scalar involution in the category of mixed Hodge structures. -/
def signIso (p : ℕ) (V : MHSCat.{0}) : V ≅ V where
  hom := Cx.sign p • 𝟙 V
  inv := Cx.sign p • 𝟙 V
  hom_inv_id := by rw [Preadditive.zsmul_comp, Category.id_comp, Cx.sign_smul_sign_smul]
  inv_hom_id := by rw [Preadditive.zsmul_comp, Category.id_comp, Cx.sign_smul_sign_smul]

theorem signIso_inv_apply (p : ℕ) (V : MHSCat.{0}) (x : V) :
    (MHSCat.hom (signIso p V).inv).toLinearMap x = Cx.sign p • x := by
  change (MHSCat.hom (Cx.sign p • 𝟙 V)).toLinearMap x = _
  rw [← Int.cast_smul_eq_zsmul ℚ (Cx.sign p), ← Int.cast_smul_eq_zsmul ℚ (Cx.sign p)]
  rfl

/-- Remove the shifts and the alternating sign in the layer comparison. -/
def shiftIso (X : SimplicialObject (SchFT K)) (p : ℕ) {i q : ℤ} (h : (p : ℤ) + q = i) :
    MHSCat.of (cellMHS (layer A m X p) s i) ≅ MHSCat.of (cellMHS (entry A m X p) s q) := by
  cases p with
  | zero =>
    obtain rfl : i = q := by omega
    exact Iso.refl _
  | succ p =>
    exact cellShiftIso s ((rowCell A m p).shift p)
        (show 1 + ((p : ℤ) + q) = i by omega) ≪≫
      cellShiftIso s (rowCell A m p) rfl ≪≫ signIso p _

theorem shiftIso_inv_apply (X : SimplicialObject (SchFT K)) (p : ℕ)
    {i q : ℤ} (h : (p : ℤ) + q = i)
    (x : (entry A m X p).HB (Sp.pt s) ℚ q) :
    (MHSCat.hom (shiftIso s A m X p h).inv).toLinearMap x =
      back A m (CellTower.cochains s) X p h x := by
  cases p with
  | zero =>
    obtain rfl : i = q := by omega
    rfl
  | succ p =>
    let Y := rowCell A m p
    let h' : 1 + ((p : ℤ) + q) = i := by omega
    change (MHSCat.hom (cellShiftIso s (Y.shift p) h').inv).toLinearMap
      ((MHSCat.hom (cellShiftIso s Y (show (p : ℤ) + q = (p : ℤ) + q by rfl)).inv).toLinearMap
        ((MHSCat.hom (signIso p (MHSCat.of (cellMHS Y s q))).inv).toLinearMap x)) = _
    erw [signIso_inv_apply, cellShiftIso_inv_apply, cellShiftIso_inv_apply]
    rfl

/-- The projection on an interval is invertible on Betti cohomology and hence on MHS. -/
def layerIso (p : ℕ) (hp : p < l) (i : ℤ) :
    MHSCat.of (cellMHS (CellTower.graded (tower A u m l) p) s i) ≅
      MHSCat.of (cellMHS (layer A m X p) s i) :=
  let f := MHSCat.ofHom (cellPull s i (projection A u m p hp))
  have := MHSCat.isIso_of_bijective f
    (qiso_projection A u m (CellTower.cochains s) p hp i)
  (asIso f).symm

def levelIso (p : ℕ) (hp : p < l) (q : ℕ) :
    MHSCat.of (cellMHS (CellTower.graded (tower A u m l) p) s ((p : ℤ) + q)) ≅
      (truncatedFunctor s q m).obj (op (level A X p)) :=
  layerIso s A u m p hp (p + q) ≪≫ shiftIso s A m X p rfl

/-- Spectral sequence of the resolution through outer degree l. -/
abbrev sequence (l : ℕ) : CohomologicalSpectralSequenceNat MHSCat.{0} 1 :=
  CellTower.sequence s (tower A u m (l + 2)) (supported s A u m _)

/-- Comparison in every retained column, including the augmentation column. -/
def firstTruncated (p q : ℕ) (hp : p ≤ l + 1) :
    ((sequence s A u m l).page 1).X (p, q) ≅
      (truncatedFunctor s q m).obj (op (level A X p)) :=
  CellTower.firstPageIso _ _ _ p q ≪≫ levelIso s A u m p (Nat.lt_succ_of_le hp) q

def firstPageIso (p q : ℕ) (hp : p ≤ l + 1) (hq : q < m) :
    ((sequence s A u m l).page 1).X (p, q) ≅
      (simplicialFunctor s q).obj (op (level A X p)) :=
  firstTruncated s A u m p q hp ≪≫ (truncationIso s q (by omega)).app (op (level A X p))

/-- Abutment before using descent of the augmentation. -/
def coneAbutment (l n : ℕ) :
    Abutment (sequence s A u m l) n (MHSCat.of (cellMHS (Cell.cone (augment A u m l)) s n)) :=
  CellTower.abutment s (tower A u m (l + 2)) (supported s A u m _)
    (CellTower.startsAcyclic_of_empty s _ (starts_empty A u m _)) n

end StackMHS.Weights.RelativeBisimplicial
