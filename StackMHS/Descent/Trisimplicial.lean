module

public import StackMHS.Descent.BisimplicialBase

/-!
# Triple comparisons of finite simplicial diagrams

The first two directions form a rectangle. Each vertex is itself an
augmented simplicial diagram in the last direction. The resulting finite
cell has the three usual face operators with signs 1, (−1)^i and (−1)^(i+j).
Its projections to rectangles are actual cell morphisms. No global
augmentation of the triple or a scheme representing the base is used.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe u v

namespace StackMHS.Descent

variable {C : Type u} [Category.{v} C]

namespace Bisimplicial

variable (n : ℕ) (X : SimplicialObject (SimplicialObject.Augmented C))

theorem augmentation_row_zero (i : Fin (n+1)) :
    (augmentation X n n).Row ⟨i,(0 : Fin (n+1))⟩ i
      (of ((X _⦋i.val⦌).hom.app (op ⦋0⦌))) := by
  have h := augmentation_row n n X i 0
  erw [SimplicialCell.augmentation_zero] at h
  exact h

theorem augmentation_row_off (i j : Fin (n+1)) (hj : j ≠ 0) :
    (augmentation X n n).Row ⟨i,j⟩ i 0 := by
  have h := augmentation_row n n X i j
  erw [(SimplicialCell.augmentation (X _⦋i.val⦌) n).f_deg j () (by
    change (j.val : ℤ) ≠ 0
    intro he
    apply hj
    apply Fin.ext
    change j.val = 0
    omega)] at h
  exact h

theorem precompIso_inv_row {D E : Type*} [Category* D] [Category* E] (φ : D ⥤ E)
    (F : E ⥤ Cell C) (X : SimplicialObject D) (n : ℕ) (i : (rows n (φ ⋙ F) X).ι) :
    (precompIso φ F X n).inv.Row i i (of (𝟙 _)) :=
  Cell.diagIso_inv_row ..

end Bisimplicial

namespace Trisimplicial

open Bisimplicial (change changeAug changeExchange)

/-- A simplicial family of augmented rows. -/
abbrev Rows (C : Type u) [Category.{v} C] :=
  SimplicialObject (SimplicialObject.Augmented C)

/-- A rectangle with an augmented simplicial object at each bidegree. -/
abbrev Grid (C : Type u) [Category.{v} C] :=
  SimplicialObject (SimplicialObject (SimplicialObject.Augmented C))

/-- Augment the second and third directions, keeping the first. -/
abbrev Cube (C : Type u) [Category.{v} C] :=
  Rows (SimplicialObject.Augmented C)

variable (n : ℕ) (Y : Grid C) (T U : Cube C) (e : (T ⋙ drop).flip ≅ U ⋙ drop)

/-- Take the n-cutoff cell in the final simplicial direction. -/
abbrev last (C : Type u) [Category.{v} C] (n : ℕ) :=
  drop ⋙ SimplicialCell.functor C n

/-- The ordinary total cell of a cubic truncation. -/
abbrev obj := Totalization.obj (last C n) (Bisimplicial.obj n n Y)

/-- Projection to the rectangle of the first two coordinates. -/
def omitLast : obj n Y ⟶ Bisimplicial.obj n n (change point Y) :=
  Totalization.mapTrans (Bisimplicial.obj n n Y) (Bisimplicial.rowAugmentation C n) ≫
    (Bisimplicial.changeIso point n n Y).hom

/-- Projection to the rectangle of the first and last coordinates. -/
def omitMiddle : obj n (T ⋙ drop) ⟶ Bisimplicial.obj n n ((T ⋙ point) ⋙ drop) :=
  Totalization.map (last C n) (Bisimplicial.augmentation T n n) ≫
    (Bisimplicial.precompIso drop (SimplicialCell.functor C n) (T ⋙ point) n).inv

/-- Change the order of the outer directions with the Koszul sign. -/
def exchange : obj n (T ⋙ drop) ≅ obj n (U ⋙ drop) :=
  (Totalization.functor (last C n)).mapIso (Bisimplicial.commonIso n T U e)

/-- Projection to the second and last coordinates. -/
def omitFirst : obj n (T ⋙ drop) ⟶ Bisimplicial.obj n n ((U ⋙ point) ⋙ drop) :=
  (exchange n T U e).hom ≫ omitMiddle n U

theorem omitLast_row (i j k : Fin (n+1)) :
    (omitLast n Y).Row ⟨⟨i,j⟩,k⟩ ⟨i,j⟩ ((SimplicialCell.augmentation
      ((Y _⦋i.val⦌) _⦋j.val⦌) n).f k ()) := by
  have h : (SimplicialCell.augmentation ((Y _⦋i.val⦌) _⦋j.val⦌) n).Row k ()
      ((SimplicialCell.augmentation ((Y _⦋i.val⦌) _⦋j.val⦌) n).f k ()) :=
    ⟨rfl, fun l h => (h (Subsingleton.elim (show Unit from l) ())).elim⟩
  have a := (Totalization.mapTrans_row (A := Bisimplicial.obj n n Y)
    (i := ⟨i,j⟩) (Bisimplicial.rowAugmentation C n) h).comp
      (Bisimplicial.changeIso_hom_row point n n Y ⟨⟨i,j⟩,()⟩)
  erw [comp_id] at a
  exact a

theorem omitLast_row_zero (i j : Fin (n+1)) :
    (omitLast n Y).Row ⟨⟨i,j⟩,(0 : Fin (n+1))⟩ ⟨i,j⟩
      (of (((Y _⦋i.val⦌) _⦋j.val⦌).hom.app (op ⦋0⦌))) := by
  have h := omitLast_row n Y i j 0
  erw [SimplicialCell.augmentation_zero] at h
  exact h

theorem omitLast_row_off (i j k : Fin (n+1)) (hk : k ≠ 0) :
    (omitLast n Y).Row ⟨⟨i,j⟩,k⟩ ⟨i,j⟩ 0 := by
  have h := omitLast_row n Y i j k
  erw [(SimplicialCell.augmentation ((Y _⦋i.val⦌) _⦋j.val⦌) n).f_deg k () (by
    change (k.val : ℤ) ≠ 0
    intro he
    apply hk
    apply Fin.ext
    change k.val = 0
    omega)] at h
  exact h

theorem omitMiddle_row_zero (i k : Fin (n+1)) :
    (omitMiddle n T).Row ⟨⟨i,(0 : Fin (n+1))⟩, k⟩ ⟨i,k⟩
      (of (((T _⦋i.val⦌).hom.app (op ⦋0⦌)).left.app (op ⦋k.val⦌))) := by
  have h := (Totalization.map_row_of (last C n)
    (Bisimplicial.augmentation_row_zero n T i)
    (SimplicialCell.map_row n ((T _⦋i.val⦌).hom.app (op ⦋0⦌)).left k)).comp
      (Bisimplicial.precompIso_inv_row drop (SimplicialCell.functor C n) (T ⋙ point) n ⟨i,k⟩)
  erw [comp_id] at h
  exact h

theorem omitMiddle_row_off (i j k : Fin (n+1)) (hj : j ≠ 0) :
    (omitMiddle n T).Row ⟨⟨i,j⟩,k⟩ ⟨i,k⟩ 0 := by
  have hz (z) : (omitMiddle n T).f ⟨⟨i,j⟩,k⟩ z = 0 := by
    rw [omitMiddle, Cell.comp_f]
    refine Finset.sum_eq_zero fun l _ => ?_
    erw [Totalization.map_row_zero (last C n)
      (Bisimplicial.augmentation_row_off n T i j hj) k l, zero_comp]
  exact ⟨hz _, fun l _ => hz l⟩

theorem exchange_hom_row (i j k : Fin (n+1)) :
    (exchange n T U e).hom.Row ⟨⟨i,j⟩,k⟩ ⟨⟨j,i⟩,k⟩
      (Bisimplicial.koszul i j •
        of (((e.hom.app (op ⦋j.val⦌)).app (op ⦋i.val⦌)).left.app (op ⦋k.val⦌))) :=
  Totalization.map_row_signed (last C n) (Bisimplicial.commonIso_hom_row n T U e i j)
    (SimplicialCell.map_row n ((e.hom.app (op ⦋j.val⦌)).app (op ⦋i.val⦌)).left k)

theorem exchange_omitLast :
    (exchange n T U e).hom ≫ omitLast n (U ⋙ drop) =
      omitLast n (T ⋙ drop) ≫ (Bisimplicial.commonIso n (changeAug point T) (changeAug point U)
        (changeExchange point T U e)).hom := by
  change Totalization.map (last C n) (Bisimplicial.commonIso n T U e).hom ≫ _ = _
  rw [omitLast, omitLast, ← Category.assoc, ← Totalization.mapTrans_natural,
    Category.assoc, Bisimplicial.changeIso_commonIso]
  exact (Category.assoc _ _ _).symm

end Trisimplicial
end StackMHS.Descent
