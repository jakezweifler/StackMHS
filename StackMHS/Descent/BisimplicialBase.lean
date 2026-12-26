module

public import StackMHS.Descent.CommonRefinement
public import StackMHS.Descent.TotalizationRows

/-!
# Changing the underlying category of a rectangle

A functor on the underlying objects can be applied after forming the
rectangle by viewing each image as a singleton cell. The resulting
total cell is naturally isomorphic to the rectangle formed from the
images. In particular this transports a common rectangular comparison
across a change of category, including its transposition sign.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open scoped Simplicial

universe u v u' v'
namespace StackMHS.Descent.Bisimplicial

open Totalization (evaluate evaluate_of)

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (φ : D ⥤ C) (n m : ℕ) (Y : SimplicialObject (SimplicialObject D))

/-- Apply φ at each bidegree. -/
abbrev change : SimplicialObject (SimplicialObject C) :=
  Y ⋙ (SimplicialObject.whiskering D C).obj φ

/-- The functorial version of the change of underlying category. -/
abbrev changeFunctor : SimplicialObject (SimplicialObject D) ⥤
    SimplicialObject (SimplicialObject C) :=
  (SimplicialObject.whiskering _ _).obj ((SimplicialObject.whiskering D C).obj φ)

/-- Apply φ and regard its value as a singleton cell. -/
abbrev singleton := φ ⋙ Cell.singleFunctor C

theorem evaluate_hor (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1)) :
    (evaluate (singleton φ) (hor n m Y i j k l)).f () () =
      hor n m (change φ Y) i j k l := by
  by_cases h : j = l
  · subst l
    erw [hor_diag, hor_diag, single_boundary φ (Y.flip _⦋j.val⦌)]
    rfl
  · erw [hor_off _ _ _ _ _ _ _ h, hor_off _ _ _ _ _ _ _ h, map_zero, Cell.zero_f]
    rfl

theorem evaluate_ver (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1)) :
    (evaluate (singleton φ) (ver n m Y i j k l)).f () () =
      ver n m (change φ Y) i j k l := by
  by_cases h : i = k
  · subst k
    erw [ver_diag, ver_diag, map_zsmul, Cell.zsmul_f, single_boundary φ (Y _⦋i.val⦌)]
    rfl
  · erw [ver_off _ _ _ _ _ _ _ h, ver_off _ _ _ _ _ _ _ h, map_zero, Cell.zero_f]
    rfl

abbrev changed := Totalization.obj (singleton φ) (obj n m Y)

theorem changed_d (i j : (changed φ n m Y).ι) :
    (changed φ n m Y).d i j = (obj n m (change φ Y)).d i.1 j.1 := by
  rw [Totalization.obj_d]
  have hz : Totalization.vertical (singleton φ) i j = 0 := by
    obtain ⟨a,b⟩ := i
    obtain ⟨c,d⟩ := j
    by_cases h : a = c
    · subst c
      rw [Totalization.vertical_self]
      exact smul_zero _
    · exact Totalization.vertical_off _ h _ _
  rw [hz, add_zero]
  erw [Totalization.block, Totalization.obj_d, map_add, Cell.add_f]
  exact congrArg₂ (· + ·) (evaluate_hor φ n m Y i.1.1 i.1.2 j.1.1 j.1.2)
    (evaluate_ver φ n m Y i.1.1 i.1.2 j.1.1 j.1.2)

/-- Forget the redundant singleton index. -/
def changeIso : changed φ n m Y ≅ obj n m (change φ Y) :=
  Cell.diagIso
    { toFun i := i.1, invFun i := ⟨i,()⟩
      left_inv := fun ⟨_,_⟩ => rfl, right_inv := fun _ => rfl }
    (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _))
    (fun i => add_zero _)
    (fun i j => by erw [id_comp, comp_id]; exact (changed_d φ n m Y i j).symm)
    (fun _ => id_comp _) (fun _ => id_comp _)

theorem changeIso_hom_row (i : (changed φ n m Y).ι) :
    (changeIso φ n m Y).hom.Row i i.1 (of (𝟙 _)) :=
  Cell.diagIso_hom_row ..

theorem singleton_row {X Z : D} (g : X ⟶ Z) :
    ((singleton φ).map g).Row () () (of (φ.map g)) :=
  ⟨rfl, fun i hi => (hi (Subsingleton.elim (show Unit from i) ())).elim⟩

theorem changeIso_natural {Y Z : SimplicialObject (SimplicialObject D)} (f : Y ⟶ Z) :
    Totalization.map (singleton φ) (map n m f) ≫ (changeIso φ n m Z).hom =
      (changeIso φ n m Y).hom ≫ map n m ((changeFunctor φ).map f) := by
  apply Cell.Hom.ext
  rintro ⟨⟨i,j⟩,_⟩ z
  have h := (Totalization.map_row_of (singleton φ) (map_row n m f i j)
    (singleton_row φ ((f.app (op ⦋i.val⦌)).app (op ⦋j.val⦌)))).comp
      (changeIso_hom_row φ n m Z ⟨⟨i,j⟩,()⟩)
  have h' := (changeIso_hom_row φ n m Y ⟨⟨i,j⟩,()⟩).comp
    (map_row n m ((changeFunctor φ).map f) i j)
  erw [comp_id] at h
  erw [id_comp] at h'
  exact h.unique h' z

theorem changeIso_transpose :
    Totalization.map (singleton φ) (transpose n m Y).hom ≫ (changeIso φ m n Y.flip).hom =
      (changeIso φ n m Y).hom ≫ (transpose n m (change φ Y)).hom := by
  apply Cell.Hom.ext
  rintro ⟨⟨i,j⟩,_⟩ z
  have h := (Totalization.map_row_signed (singleton φ) (transpose_hom_row n m Y i j)
    (singleton_row φ (𝟙 ((obj n m Y).X ⟨i,j⟩)))).comp
      (changeIso_hom_row φ m n Y.flip ⟨⟨j,i⟩,()⟩)
  have h' := (changeIso_hom_row φ n m Y ⟨⟨i,j⟩,()⟩).comp
    (transpose_hom_row n m (change φ Y) i j)
  erw [comp_id, φ.map_id] at h
  erw [id_comp] at h'
  exact h.unique h' z

open SimplicialObject.Augmented (drop point)

/-- Change the category of an augmented family. -/
abbrev changeAug (X : SimplicialObject (SimplicialObject.Augmented D)) :=
  X ⋙ (SimplicialObject.Augmented.whiskering D C).obj φ

variable (X Z : SimplicialObject (SimplicialObject.Augmented D))
    (e : (X ⋙ drop).flip ≅ Z ⋙ drop)

/-- Transport an identification of the two underlying rectangular diagrams. -/
def changeExchange : (changeAug φ X ⋙ drop).flip ≅ changeAug φ Z ⋙ drop :=
  (changeFunctor φ).mapIso e

theorem commonIso_hom_row (i j : Fin (n+1)) :
    (commonIso n X Z e).hom.Row ⟨i,j⟩ ⟨j,i⟩
      (koszul i j • of ((e.hom.app (op ⦋j.val⦌)).app (op ⦋i.val⦌))) := by
  have h := (transpose_hom_row n n (X ⋙ drop) i j).comp (map_row n n e.hom j i)
  erw [zsmul_comp, id_comp] at h
  exact h

/-- Compatibility with comparison through a common rectangle. -/
theorem changeIso_commonIso :
    Totalization.map (singleton φ) (commonIso n X Z e).hom ≫
      (changeIso φ n n (Z ⋙ drop)).hom =
    (changeIso φ n n (X ⋙ drop)).hom ≫
      (commonIso n (changeAug φ X) (changeAug φ Z) (changeExchange φ X Z e)).hom := by
  rw [commonIso_hom, Totalization.map_comp, Category.assoc, changeIso_natural,
    ← Category.assoc, changeIso_transpose, Category.assoc]
  rfl

end StackMHS.Descent.Bisimplicial
