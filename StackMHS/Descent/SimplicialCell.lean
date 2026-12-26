module

public import StackMHS.Betti.Cell.Ops
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# Finite formal complexes of simplicial objects

In degrees 0 through n take one formal cell per simplicial degree, with the
alternating sum of face maps as differential. There is no additivity assumption
on the original category. We use the preadditive category of formal cells:
first apply `Cell.singleFunctor` levelwise and then take mathlib's alternating
face map complex. Reading its matrix entries gives the formal integral
differentials, including their square-zero and naturality identities.

See the Stacks Project, Tag 0194, for the alternating face construction.
This adapter uses the ported OpenAI `Cell` and `ZArrow` API in `Betti.Cell`.
It makes no descent or independence assertion.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicTopology
open OAI.NumberTheory.Transcendence
open scoped Simplicial

universe v u w

namespace StackMHS.Descent.SimplicialCell

variable {C : Type u} [Category.{v} C]

/-- The alternating complex after linearizing each simplicial level. -/
def alternating (X : SimplicialObject C) : ChainComplex (Cell C) ℕ :=
  (alternatingFaceMapComplex (Cell C)).obj (X ⋙ Cell.singleFunctor C)

/-- A formal integral boundary between the two specified levels. -/
def boundary (X : SimplicialObject C) (i j : ℕ) : X _⦋i⦌ ⟶ℤ X _⦋j⦌ :=
  Cell.singleEquiv.symm ((alternating X).d i j)

theorem singleZ_boundary (X : SimplicialObject C) (i j : ℕ) :
    Cell.singleZ (boundary X i j) = (alternating X).d i j :=
  Cell.singleEquiv.apply_symm_apply _

/-- The only possibly nonzero entries go from degree j+1 to degree j.
The sign of the zeroth face is positive. -/
theorem boundary_succ (X : SimplicialObject C) (j : ℕ) :
    boundary X (j + 1) j =
      ∑ r : Fin (j + 2), (-1 : ℤ) ^ r.val • FreeAddCommGroup.of (X.δ r) := by
  apply Cell.singleEquiv.injective
  rw [Cell.singleEquiv_apply, singleZ_boundary, Cell.singleEquiv_apply, Cell.singleZ_sum]
  refine (alternatingFaceMapComplex_obj_d (X ⋙ Cell.singleFunctor C) j).trans ?_
  unfold AlternatingFaceMapComplex.objD
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Cell.singleZ_zsmul]
  rfl

theorem boundary_zero (X : SimplicialObject C) (i j : ℕ) (h : i ≠ j + 1) :
    boundary X i j = 0 := by
  apply Cell.singleEquiv.injective
  rw [Cell.singleEquiv_apply, singleZ_boundary, map_zero]
  exact (alternating X).shape i j h.symm

theorem boundary_comp_boundary (X : SimplicialObject C) (i j k : ℕ) :
    ZArrow.comp (boundary X i j) (boundary X j k) = 0 := by
  apply Cell.singleEquiv.injective
  rw [Cell.singleEquiv_apply, Cell.singleZ_comp, singleZ_boundary, singleZ_boundary, map_zero]
  exact (alternating X).d_comp_d i j k

variable {X Y Z : SimplicialObject C}

/-- Naturality of the integral boundary with respect to simplicial maps. -/
theorem boundary_natural (f : X ⟶ Y) (i j : ℕ) :
    ZArrow.comp (FreeAddCommGroup.of (f.app (op ⦋i⦌))) (boundary Y i j) =
      ZArrow.comp (boundary X i j) (FreeAddCommGroup.of (f.app (op ⦋j⦌))) := by
  apply Cell.singleEquiv.injective
  rw [Cell.singleEquiv_apply, Cell.singleEquiv_apply, Cell.singleZ_comp, Cell.singleZ_comp,
    singleZ_boundary, singleZ_boundary]
  exact ((alternatingFaceMapComplex (Cell C)).map
    (Functor.whiskerRight f (Cell.singleFunctor C))).comm i j

/-- The finite formal complex with one cell Xᵢ for every 0 ≤ i ≤ n. -/
@[implicit_reducible] def obj (n : ℕ) (X : SimplicialObject C) : Cell C where
  ι := Fin (n + 1)
  deg i := i.val
  X i := X _⦋i.val⦌
  d i j := boundary X i.val j.val
  d_deg i j h := boundary_zero X i.val j.val (by omega)
  dd i k := Finset.sum_eq_zero fun j _ => boundary_comp_boundary X i.val j.val k.val

@[simp] theorem obj_deg (n : ℕ) (X : SimplicialObject C) (i : Fin (n + 1)) :
    (obj n X).deg i = i.val := rfl

@[simp] theorem obj_X (n : ℕ) (X : SimplicialObject C) (i : Fin (n + 1)) :
    (obj n X).X i = X _⦋i.val⦌ := rfl

@[simp] theorem obj_d (n : ℕ) (X : SimplicialObject C) (i j : Fin (n + 1)) :
    (obj n X).d i j = boundary X i.val j.val := rfl

/-- A simplicial map induces the levelwise diagonal matrix. -/
def map (n : ℕ) (f : X ⟶ Y) : obj n X ⟶ obj n Y :=
  Cell.diag (Equiv.refl (Fin (n + 1))) (fun i => FreeAddCommGroup.of (f.app (op ⦋i.val⦌)))
    (fun _ => rfl) (fun i j => boundary_natural f i.val j.val)

theorem map_row (n : ℕ) (f : X ⟶ Y) (i : Fin (n + 1)) :
    Cell.Hom.Row (map n f) i i (FreeAddCommGroup.of (f.app (op ⦋i.val⦌))) :=
  Cell.diag_row ..

@[simp] theorem map_id (n : ℕ) (X : SimplicialObject C) : map n (𝟙 X) = 𝟙 (obj n X) :=
  Cell.Hom.ext fun i j => (map_row n (𝟙 X) i).unique (Cell.Hom.Row.id i) j

@[simp] theorem map_comp (n : ℕ) (f : X ⟶ Y) (g : Y ⟶ Z) :
    map n (f ≫ g) = map n f ≫ map n g := by
  refine Cell.Hom.ext fun i j => (map_row n (f ≫ g) i).unique ?_ j
  have h := (map_row n f i).comp (map_row n g i)
  rw [ZArrow.of_comp_of] at h
  exact h

/-- Finite alternating chains as a functor into formal complexes. -/
def functor (C : Type u) [Category.{v} C] (n : ℕ) : SimplicialObject C ⥤ Cell C where
  obj := obj n
  map := map n
  map_id := map_id n
  map_comp := map_comp n

/-- Cochains of the finite alternating complex, contravariant in the diagram. -/
def cochains (P : Cᵒᵖ ⥤ Cx.{w}) (n : ℕ) : (SimplicialObject C)ᵒᵖ ⥤ Cx.{w} :=
  (functor C n).op ⋙ Cell.cohFunctor P

theorem val_pull_map (P : Cᵒᵖ ⥤ Cx.{w}) (n : ℕ) (f : X ⟶ Y)
    {m : ℤ} (x : ((obj n Y).coh P).E m) (i : Fin (n + 1)) (q : ℤ) :
    ((Cell.pull P (map n f)).f m x).val i q =
      (P.map (f.app (op ⦋i.val⦌)).op).f q (x.val i q) := by
  rw [(map_row n f i).val_pull, ZArrow.act_of]

/-- First boundary, the difference of the two vertex maps. -/
theorem boundary_one (X : SimplicialObject C) :
    boundary X 1 0 = FreeAddCommGroup.of (X.δ (0 : Fin 2)) -
      FreeAddCommGroup.of (X.δ (1 : Fin 2)) := by
  rw [boundary_succ X 0, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- The horizontal coboundary acts by the alternating sum of face pullbacks. -/
theorem act_boundary_succ (P : Cᵒᵖ ⥤ Cx.{w}) (X : SimplicialObject C) (j : ℕ) :
    ZArrow.act P (boundary X (j + 1) j) =
      ∑ r : Fin (j + 2), (-1 : ℤ) ^ r.val • P.map (X.δ r).op := by
  rw [boundary_succ, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_zsmul, ZArrow.act_of]

/-- Truncating through degree zero recovers the single cell of X₀. -/
def zeroIso (X : SimplicialObject C) : Cell.single (X _⦋0⦌) ≅ obj 0 X :=
  Cell.diagIso (Equiv.ofUnique Unit (Fin 1))
    (fun _ => FreeAddCommGroup.of (𝟙 (X _⦋0⦌))) (fun _ => FreeAddCommGroup.of (𝟙 (X _⦋0⦌)))
    (fun _ => rfl)
    (fun _ _ => (ZArrow.id_comp (boundary X 0 0)).trans
      ((boundary_zero X 0 0 (by decide)).trans (ZArrow.comp_id (0 : X _⦋0⦌ ⟶ℤ X _⦋0⦌)).symm))
    (fun _ => ZArrow.id_comp (FreeAddCommGroup.of (𝟙 (X _⦋0⦌))))
    (fun _ => ZArrow.id_comp (FreeAddCommGroup.of (𝟙 (X _⦋0⦌))))

theorem zeroIso_hom_row (X : SimplicialObject C) :
    Cell.Hom.Row (zeroIso X).hom () (0 : Fin 1) (FreeAddCommGroup.of (𝟙 (X _⦋0⦌))) := by
  unfold zeroIso
  exact Cell.diagIso_hom_row ..

theorem zeroIso_natural (f : X ⟶ Y) :
    (zeroIso X).hom ≫ map 0 f = Cell.singleMap (f.app (op ⦋0⦌)) ≫ (zeroIso Y).hom := by
  have hf : Cell.Hom.Row (Cell.singleMap (f.app (op ⦋0⦌))) () ()
      (FreeAddCommGroup.of (f.app (op ⦋0⦌))) :=
    ⟨rfl, fun k hk => (hk (Subsingleton.elim (show Unit from k) ())).elim⟩
  apply Cell.Hom.ext
  intro i j
  cases i
  have hl := (zeroIso_hom_row X).comp (map_row 0 f 0)
  have hr := hf.comp (zeroIso_hom_row Y)
  erw [ZArrow.id_comp] at hl
  erw [ZArrow.comp_id] at hr
  exact hl.unique hr j

/-- The degree-zero identification is natural in the full simplicial object. -/
def zeroNatIso (C : Type u) [Category.{v} C] :
    (CategoryTheory.evaluation _ C).obj (op ⦋0⦌) ⋙ Cell.singleFunctor C ≅ functor C 0 :=
  NatIso.ofComponents zeroIso (fun f => (zeroIso_natural f).symm)

end StackMHS.Descent.SimplicialCell
