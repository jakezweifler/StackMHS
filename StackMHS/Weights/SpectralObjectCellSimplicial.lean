module

public import StackMHS.Weights.SpectralObjectCellInterval
public import StackMHS.Weights.SpectralObject
public import StackMHS.Descent.Truncation

/-!
# The finite cell tower of a simplicial object

Index by the number of levels present. Stage zero is the empty cell.
Stage p+1 is the alternating simplicial chain complex through degree p.
For mathlib spectral objects we reverse these stages, so the p-th column
is obtained from the cone of the inclusion of stage p into stage p+1.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell

namespace StackMHS.Weights.SimplicialTower

variable {C : Type*} [Category* C] {i j k l : ℕ} {X Y Z : SimplicialObject C}

/-- The finite alternating cell complex with exactly the first p levels. -/
def partialCell (X : SimplicialObject C) : ℕ → Cell C
  | 0 => Cell.empty _
  | p + 1 => obj p X

/-- The inclusion of earlier stages. -/
def inc (X : SimplicialObject C) {i j : ℕ} (h : i ≤ j) :
    partialCell X i ⟶ partialCell X j := by
  cases i with
  | zero => exact 0
  | succ i =>
    cases j with
    | zero => omega
    | succ j => exact incl X (Nat.le_of_succ_le_succ h)

@[simp] theorem inc_refl (X : SimplicialObject C) (i : ℕ) :
    inc X (le_refl i) = 𝟙 _ := by
  cases i with
  | zero => exact @Subsingleton.elim (Cell.empty C ⟶ Cell.empty C) _ _ _
  | succ i => exact incl_refl X i

@[simp] theorem inc_comp (X : SimplicialObject C) (h : i ≤ j) (h' : j ≤ k) :
    inc X h ≫ inc X h' = inc X (h.trans h') := by
  cases i with
  | zero => exact @Subsingleton.elim (Cell.empty C ⟶ partialCell X k) _ _ _
  | succ i =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact incl_trans X (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ h')

/-- A simplicial map induces the levelwise diagonal maps between all stages. -/
def atStage (f : X ⟶ Y) : (i : ℕ) → (partialCell X i ⟶ partialCell Y i)
  | 0 => 𝟙 (Cell.empty C)
  | p + 1 => map p f

@[simp] theorem atStage_id (X : SimplicialObject C) (i : ℕ) : atStage (𝟙 X) i = 𝟙 _ := by
  cases i with
  | zero => rfl
  | succ i => exact map_id _ _

@[simp] theorem atStage_comp (f : X ⟶ Y) (g : Y ⟶ Z) (i : ℕ) :
    atStage (f ≫ g) i = atStage f i ≫ atStage g i := by
  cases i with
  | zero => exact (Category.id_comp _).symm
  | succ i => exact map_comp _ _ _

theorem inc_naturality (f : X ⟶ Y) (h : i ≤ j) :
    atStage f i ≫ inc Y h = inc X h ≫ atStage f j := by
  cases i with
  | zero => exact @Subsingleton.elim (Cell.empty C ⟶ partialCell Y j) _ _ _
  | succ i =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact incl_natural f (Nat.le_of_succ_le_succ h)

/-- The new cell obtained by adding the simplicial degree p. -/
abbrev piece (X : SimplicialObject C) (p : ℕ) := Cell.cone (inc X (Nat.le_succ p))

/-- The number of levels present at a reversed index. -/
abbrev count (i : Fin (l + 1)) := l - i.val

theorem count_antitone : Antitone (@count l) :=
  fun _ _ hij => Nat.sub_le_sub_left hij _

theorem count_cut (p : ℕ) (hp : p ≤ l) : count (FiniteTower.cut l p) = p := by
  change l - min ((l : ℤ) - p).toNat l = p
  omega

/-- The reversed finite diagram used for the spectral sequence. -/
def tower (l : ℕ) (X : SimplicialObject C) : Fin (l + 1) ⥤ (Cell C)ᵒᵖ where
  obj i := op (partialCell X (count i))
  map f := (inc X (count_antitone (leOfHom f))).op
  map_id i := by rw [inc_refl, op_id]
  map_comp f g := by rw [← op_comp, inc_comp]

/-- Functoriality in simplicial maps. -/
def towerFunctor (C : Type*) [Category* C] (l : ℕ) :
    (SimplicialObject C)ᵒᵖ ⥤ Fin (l + 1) ⥤ (Cell C)ᵒᵖ where
  obj X := tower l X.unop
  map f :=
    { app i := (atStage f.unop (count i)).op
      naturality i j g := by
        change (inc _ _).op ≫ _ = _ ≫ (inc _ _).op
        rw [← op_comp, ← op_comp, inc_naturality] }
  map_id X := by
    apply NatTrans.ext
    funext i
    simp only [unop_id, atStage_id, op_id, NatTrans.id_app]
    rfl
  map_comp f g := by
    apply NatTrans.ext
    funext i
    simp only [unop_comp, atStage_comp, op_comp, NatTrans.comp_app]
    rfl

theorem first (X : SimplicialObject C) (l : ℕ) :
    ((tower l X).obj ⊤).unop = Cell.empty C := by
  change partialCell X (l - l) = _
  rw [Nat.sub_self]
  rfl

theorem last (X : SimplicialObject C) (l : ℕ) :
    ((tower (l + 1) X).obj ⊥).unop = obj l X := rfl

theorem interval_eq_piece (X : SimplicialObject C) (p : ℕ) (hp : p < l) :
    Cell.cone (CellTower.transition (tower l X) (FiniteTower.columnArrow l p)) = piece X p := by
  have eq {i j : ℕ} (hi : i = p) (hj : j = p + 1) (h : i ≤ j) :
      Cell.cone (inc X h) = piece X p := by
    subst i j
    rfl
  have he : count (FiniteTower.cut l (p + 1)) = p + 1 := by
    simpa using count_cut (p + 1) hp
  exact eq (count_cut p hp.le) he (count_antitone (leOfHom (FiniteTower.columnArrow l p)))

end StackMHS.Weights.SimplicialTower
