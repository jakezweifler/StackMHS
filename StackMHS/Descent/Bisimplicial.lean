module

public import StackMHS.Descent.TotalCochains
public import StackMHS.Descent.Split

/-!
# Finite formal complexes of bisimplicial diagrams

The (n,m)-rectangle is the totalization of the first n+1 outer levels
with the first m+1 inner levels, with the usual Koszul sign. Augmenting
the rows induces an actual morphism of finite formal complexes. Thus
its contravariant cohomology map is available to any realization of cells.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open scoped Simplicial

universe u v u' v' u'' v'' w

namespace StackMHS.Descent.Bisimplicial

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    {E : Type u''} [Category.{v''} E]

open Totalization (evaluate evaluate_of)
open SimplicialCell (boundary boundary_succ boundary_zero)

/-- Totalization of a finite simplicial diagram of cells obtained via F. -/
abbrev rows (n : ℕ) (F : D ⥤ Cell C) (X : SimplicialObject D) :=
  Totalization.obj F (SimplicialCell.obj n X)

theorem map_row_rows {X Y : SimplicialObject D} (n : ℕ) (F : D ⥤ Cell C) (f : X ⟶ Y)
    (i : Fin (n+1)) {j : (F.obj (X _⦋i.val⦌)).ι} {k : (F.obj (Y _⦋i.val⦌)).ι}
    {a : (F.obj (X _⦋i.val⦌)).X j ⟶ℤ (F.obj (Y _⦋i.val⦌)).X k}
    (h : (F.map (f.app (op ⦋i.val⦌))).Row j k a) :
    (Totalization.map F (SimplicialCell.map n f)).Row ⟨i,j⟩ ⟨i,k⟩ a := by
  constructor
  · simp only [Totalization.map_f, Totalization.block, (SimplicialCell.map_row n f i).eq,
      evaluate_of]
    exact h.eq
  · rintro ⟨l,r⟩ hne
    simp only [Totalization.map_f, Totalization.block]
    by_cases e : l = i
    · subst l
      rw [(SimplicialCell.map_row n f i).eq, evaluate_of]
      exact h.off r (fun h => hne (congrArg (Sigma.mk i) h))
    · rw [(SimplicialCell.map_row n f i).off _ e, map_zero, Cell.zero_f]

section Change

variable (φ : D ⥤ E) (F : E ⥤ Cell C) (X : SimplicialObject D)

theorem evaluate_boundary (i j : ℕ) :
    evaluate F (boundary (X ⋙ φ) i j) = evaluate (φ ⋙ F) (boundary X i j) := by
  by_cases h : i = j + 1
  · subst i
    simp only [boundary_succ, map_sum, map_zsmul, evaluate_of]
    rfl
  · rw [boundary_zero _ _ _ h, boundary_zero _ _ _ h, map_zero, map_zero]

theorem precomp_d (n : ℕ) (i j : (rows n F (X ⋙ φ)).ι) :
    (rows n F (X ⋙ φ)).d i j = (rows n (φ ⋙ F) X).d i j := by
  rw [Totalization.obj_d, Totalization.obj_d]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg (fun f => f.f i.2 j.2) (evaluate_boundary φ F X i.1.val j.1.val)
  · rfl

/-- Taking a finite alternating complex commutes with precomposing F
by an arbitrary functor. -/
def precompIso (n : ℕ) : rows n F (X ⋙ φ) ≅ rows n (φ ⋙ F) X :=
  Cell.diagIso (Equiv.refl _) (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))
    (fun _ => rfl)
    (fun i j => (id_comp ((rows n (φ ⋙ F) X).d i j)).trans
      ((precomp_d φ F X n i j).symm.trans (comp_id _).symm))
    (fun _ => id_comp _) (fun _ => id_comp _)

theorem precompIso_hom_row (n : ℕ) (i : (rows n F (X ⋙ φ)).ι) :
    (precompIso φ F X n).hom.Row i i (of (𝟙 _)) :=
  Cell.diagIso_hom_row ..

end Change

section Single

variable (φ : D ⥤ C) (X : SimplicialObject D)

theorem single_boundary (i j : ℕ) :
    evaluate (φ ⋙ Cell.singleFunctor C) (boundary X i j) =
      Cell.singleZ (boundary (X ⋙ φ) i j) := by
  by_cases h : i = j + 1
  · subst i
    simp only [boundary_succ, map_sum, map_zsmul, evaluate_of, Cell.singleZ_sum,
      Cell.singleZ_zsmul, Cell.singleZ_of]
    rfl
  · rw [boundary_zero _ _ _ h, boundary_zero _ _ _ h, map_zero, Cell.singleZ_zero]

abbrev singleRows (n : ℕ) := rows n (φ ⋙ Cell.singleFunctor C) X

theorem single_d (n : ℕ) (i j : (singleRows φ X n).ι) :
    (singleRows φ X n).d i j = (SimplicialCell.obj n (X ⋙ φ)).d i.1 j.1 := by
  rw [Totalization.obj_d]
  have hv : Totalization.vertical (φ ⋙ Cell.singleFunctor C) i j = 0 := by
    obtain ⟨a,b⟩ := i
    obtain ⟨c,d⟩ := j
    by_cases e : a = c
    · subst c
      rw [Totalization.vertical_self]
      exact smul_zero _
    · exact Totalization.vertical_off _ e b d
  rw [hv, add_zero]
  exact congrArg (fun f => f.f i.2 j.2) (single_boundary φ X i.1.val j.1.val)

/-- A simplicial diagram of singleton cells is just the ordinary
finite simplicial complex. -/
def singleIso (n : ℕ) : singleRows φ X n ≅ SimplicialCell.obj n (X ⋙ φ) :=
  Cell.diagIso
    { toFun i := i.1, invFun i := ⟨i,()⟩
      left_inv := fun ⟨_,_⟩ => rfl, right_inv := fun _ => rfl }
    (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))
    (fun i => add_zero _)
    (fun i j => by rw [id_comp, comp_id]; exact (single_d φ X n i j).symm)
    (fun _ => id_comp _) (fun _ => id_comp _)

theorem singleIso_hom_row (n : ℕ) (i : (singleRows φ X n).ι) :
    (singleIso φ X n).hom.Row i i.1 (of (𝟙 _)) :=
  Cell.diagIso_hom_row ..

end Single

/-- Finite (n,m)-rectangle of a bisimplicial diagram. The first index
is the outer simplicial degree. -/
abbrev obj (n m : ℕ) (Y : SimplicialObject (SimplicialObject C)) :=
  rows n (SimplicialCell.functor C m) Y

variable (n m : ℕ) {Y Z W : SimplicialObject (SimplicialObject C)}

/-- The levelwise map of rectangles. -/
def map (f : Y ⟶ Z) : obj n m Y ⟶ obj n m Z :=
  Totalization.map (SimplicialCell.functor C m) (SimplicialCell.map n f)

theorem map_row (f : Y ⟶ Z) (i : Fin (n+1)) (j : Fin (m+1)) :
    (map n m f).Row ⟨i,j⟩ ⟨i,j⟩ (of ((f.app (op ⦋i.val⦌)).app (op ⦋j.val⦌))) :=
  map_row_rows n (SimplicialCell.functor C m) f i (SimplicialCell.map_row m _ j)

@[simp] theorem map_id (Y : SimplicialObject (SimplicialObject C)) :
    map n m (𝟙 Y) = 𝟙 (obj n m Y) := by
  simp [map, obj, rows]

@[simp] theorem map_comp (f : Y ⟶ Z) (g : Z ⟶ W) :
    map n m (f ≫ g) = map n m f ≫ map n m g := by
  simp [map]

def functor (C : Type u) [Category.{v} C] (n m : ℕ) :
    SimplicialObject (SimplicialObject C) ⥤ Cell C where
  obj := obj n m
  map := map n m
  map_id := map_id n m
  map_comp := map_comp n m

open SimplicialObject.Augmented (drop point)

/-- The inner augmentation as a transformation of cell-valued functors. -/
def rowAugmentation (C : Type u) [Category.{v} C] (m : ℕ) :
    drop ⋙ SimplicialCell.functor C m ⟶ point ⋙ Cell.singleFunctor C where
  app Y := SimplicialCell.augmentation Y m
  naturality _ _ f := SimplicialCell.augmentation_natural m f

variable (X : SimplicialObject (SimplicialObject.Augmented C))

/-- Augment every row. This is a map of formal cells in C itself. -/
def augmentation (X : SimplicialObject (SimplicialObject.Augmented C)) (n m : ℕ) :
    obj n m (X ⋙ drop) ⟶ SimplicialCell.obj n (X ⋙ point) :=
  (precompIso drop (SimplicialCell.functor C m) X n).hom ≫
    Totalization.mapTrans (SimplicialCell.obj n X) (rowAugmentation C m) ≫
    (singleIso point X n).hom

theorem rowAugmentation_row (i : Fin (n+1)) (j : Fin (m+1)) :
    (Totalization.mapTrans (SimplicialCell.obj n X) (rowAugmentation C m)).Row
      ⟨i,j⟩ ⟨i,()⟩ ((SimplicialCell.augmentation (X _⦋i.val⦌) m).f j ()) := by
  constructor
  · exact Totalization.diag_self (A := SimplicialCell.obj n X) (rowAugmentation C m) i j ()
  · rintro ⟨l,r⟩ h
    have hl : i ≠ l := by
      intro e
      subst l
      exact h rfl
    exact Totalization.diag_off (A := SimplicialCell.obj n X) (rowAugmentation C m) hl j r

theorem augmentation_row (i : Fin (n+1)) (j : Fin (m+1)) :
    (augmentation X n m).Row ⟨i,j⟩ i ((SimplicialCell.augmentation (X _⦋i.val⦌) m).f j ()) := by
  have h := (precompIso_hom_row drop (SimplicialCell.functor C m) X n ⟨i,j⟩).comp
    ((rowAugmentation_row n m X i j).comp (singleIso_hom_row point X n ⟨i,()⟩))
  erw [id_comp, comp_id] at h
  exact h

theorem augmentation_natural {X X' : SimplicialObject (SimplicialObject.Augmented C)}
    (f : X ⟶ X') :
    map n m (Functor.whiskerRight f drop) ≫ augmentation X' n m =
      augmentation X n m ≫ SimplicialCell.map n (Functor.whiskerRight f point) := by
  apply Cell.Hom.ext
  rintro ⟨i,j⟩ k
  have e := congrArg (fun g => g.f j ())
    (SimplicialCell.augmentation_natural m (f.app (op ⦋i.val⦌)))
  erw [(SimplicialCell.map_row m (f.app (op ⦋i.val⦌)).left j).comp_entry, SimplicialCell.comp_single_entry] at e
  have h := (map_row n m (Functor.whiskerRight f drop) i j).comp
    (augmentation_row n m X' i j)
  erw [e] at h
  exact h.unique ((augmentation_row n m X i j).comp
    (SimplicialCell.map_row n (Functor.whiskerRight f point) i)) k

end StackMHS.Descent.Bisimplicial
