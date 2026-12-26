/-
The sparse inclusion and its monomorphism proof adapt the method of
OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/MixedTate/Cell/Peel.lean, Cell.Cut.incl.
Here the source is indexed directly by Fin (n + 1), and the inclusion
is natural in simplicial objects and in the truncation level.
-/
module

public import StackMHS.Descent.SimplicialCell
public import StackMHS.Betti.Cell.Map

/-!
# Truncation maps for the finite simplicial cell complex

For n ≤ m the first n+1 chain degrees form a subcomplex of the first m+1
degrees. Thus the formal cells have covariant inclusions and the cochains
have contravariant restriction maps. No assertion of descent is made.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open scoped Simplicial

universe v u w

namespace StackMHS.Descent.SimplicialCell

variable {C : Type u} [Category.{v} C] {n m k : ℕ}

/-- Regard a degree at the shorter truncation as one in the longer truncation. -/
abbrev index (h : n ≤ m) (i : Fin (n + 1)) : Fin (m + 1) :=
  ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ h)⟩

@[simp] theorem index_val (h : n ≤ m) (i : Fin (n + 1)) :
    (index h i).val = i.val := rfl

theorem index_injective (h : n ≤ m) : Function.Injective (index h) :=
  fun _ _ hij => Fin.ext (congrArg (fun j : Fin (m + 1) => j.val) hij)

/-- The inclusion matrix preserves the differential, since boundaries lower
degree and cannot hit a level beyond the shorter truncation. -/
theorem boundary_incl (X : SimplicialObject C) (h : n ≤ m)
    (i : Fin (n + 1)) (k : Fin (m + 1)) :
    boundary X i.val k.val =
      ∑ j : Fin (n + 1), ZArrow.comp (boundary X i.val j.val)
        (ZArrow.delta (fun r : Fin (m + 1) => X _⦋r.val⦌) (index h j) k) := by
  by_cases hk : k.val < n + 1
  · obtain ⟨j, rfl⟩ : ∃ j, index h j = k := ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    rw [Fintype.sum_eq_single j (fun l hl => by
      rw [ZArrow.delta_of_ne _ ((index_injective h).ne hl), ZArrow.comp_zero])]
    rw [ZArrow.delta_self]
    exact (ZArrow.comp_id _).symm
  · rw [boundary_zero X i.val k.val (by omega)]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : index h j ≠ k := by
      intro he
      have hv := congrArg Fin.val he
      rw [index_val] at hv
      omega
    rw [ZArrow.delta_of_ne _ hne, ZArrow.comp_zero]

/-- Inclusion of the shorter truncation as a subcomplex of the longer one. -/
def incl (X : SimplicialObject C) (h : n ≤ m) : obj n X ⟶ obj m X where
  f i k := ZArrow.delta (obj m X).X (index h i) k
  f_deg i k hk := ZArrow.delta_of_ne _ fun he => hk (he ▸ rfl)
  comm i k := by
    exact (ZArrow.delta_comp (obj m X).X (fun j => (obj m X).d j k) (index h i)).trans
      (boundary_incl X h i k)

theorem incl_spot (X : SimplicialObject C) (h : n ≤ m) (i : Fin (n + 1)) :
    Cell.Hom.Spot (incl X h) i (index h i) (FreeAddCommGroup.of (𝟙 (X _⦋i.val⦌))) :=
  ⟨⟨ZArrow.delta_self .., fun _ hi => ZArrow.delta_of_ne _ hi.symm⟩,
    fun _ hi => ZArrow.delta_of_ne _ ((index_injective h).ne hi)⟩

instance incl_mono (X : SimplicialObject C) (h : n ≤ m) : Mono (incl X h) where
  right_cancellation f g he := Cell.Hom.ext fun i j => by
    have hh := congrArg (fun a => a.f i (index h j)) he
    rw [(incl_spot X h j).pre, (incl_spot X h j).pre] at hh
    exact (ZArrow.comp_id _).symm.trans (hh.trans (ZArrow.comp_id _))

@[simp] theorem incl_refl (X : SimplicialObject C) (n : ℕ) :
    incl X (le_refl n) = 𝟙 (obj n X) :=
  Cell.Hom.ext fun i j => (incl_spot X _ i).toRow.unique (Cell.Hom.Row.id i) j

@[simp] theorem incl_trans (X : SimplicialObject C) (h : n ≤ m) (h' : m ≤ k) :
    incl X h ≫ incl X h' = incl X (h.trans h') := by
  apply Cell.Hom.ext
  intro i j
  have hl := (incl_spot X h i).toRow.comp (incl_spot X h' (index h i)).toRow
  erw [ZArrow.id_comp] at hl
  exact hl.unique (incl_spot X (h.trans h') i).toRow j

theorem incl_natural {X Y : SimplicialObject C} (f : X ⟶ Y) (h : n ≤ m) :
    map n f ≫ incl Y h = incl X h ≫ map m f := by
  apply Cell.Hom.ext
  intro i j
  have hl := (map_row n f i).comp (incl_spot Y h i).toRow
  have hr := (incl_spot X h i).toRow.comp (map_row m f (index h i))
  erw [ZArrow.comp_id] at hl
  erw [ZArrow.id_comp] at hr
  exact hl.unique hr j

/-- Truncation inclusions are natural in the simplicial object. -/
def inclusion (C : Type u) [Category.{v} C] (h : n ≤ m) : functor C n ⟶ functor C m where
  app X := incl X h
  naturality _ _ f := incl_natural f h

@[simp] theorem inclusion_refl (C : Type u) [Category.{v} C] (n : ℕ) :
    inclusion C (le_refl n) = 𝟙 (functor C n) :=
  NatTrans.ext (funext fun X => incl_refl X n)

@[simp] theorem inclusion_trans (C : Type u) [Category.{v} C] (h : n ≤ m) (h' : m ≤ k) :
    inclusion C h ≫ inclusion C h' = inclusion C (h.trans h') :=
  NatTrans.ext (funext fun X => incl_trans X h h')

/-- The directed system of finite simplicial complexes, natural in the input. -/
def truncations (C : Type u) [Category.{v} C] : ℕ ⥤ SimplicialObject C ⥤ Cell C where
  obj := functor C
  map f := inclusion C (leOfHom f)
  map_id i := inclusion_refl C i
  map_comp f g := (inclusion_trans C (leOfHom f) (leOfHom g)).symm

variable (P : Cᵒᵖ ⥤ Cx.{w})

/-- A cochain on a longer truncation restricts by forgetting the extra levels. -/
theorem val_pull_incl (X : SimplicialObject C) (h : n ≤ m)
    {a : ℤ} (x : ((obj m X).coh P).E a) (i : Fin (n + 1)) (q : ℤ) :
    ((Cell.pull P (incl X h)).f a x).val i q = x.val (index h i) q := by
  rw [(incl_spot X h i).toRow.val_pull]
  erw [ZArrow.act_of, op_id, P.map_id]
  rfl

/-- Restriction to the lower truncation as a natural transformation of cochain functors. -/
def restriction (h : n ≤ m) : cochains P m ⟶ cochains P n :=
  Functor.whiskerRight (NatTrans.op (inclusion C h)) (Cell.cohFunctor P)

@[simp] theorem restriction_app (h : n ≤ m) (X : SimplicialObject C) :
    (restriction P h).app (op X) = Cell.pull P (incl X h) := rfl

@[simp] theorem restriction_refl (n : ℕ) :
    restriction P (le_refl n) = 𝟙 (cochains P n) :=
  NatTrans.ext (funext fun X => by
    change Cell.pull P (incl X.unop (le_refl n)) = 𝟙 ((obj n X.unop).coh P)
    rw [incl_refl, Cell.pull_id])

@[simp] theorem restriction_trans (h : n ≤ m) (h' : m ≤ k) :
    restriction P h' ≫ restriction P h = restriction P (h.trans h') :=
  NatTrans.ext (funext fun X => by
    change Cell.pull P (incl X.unop h') ≫ Cell.pull P (incl X.unop h) =
      Cell.pull P (incl X.unop (h.trans h'))
    rw [← Cell.pull_comp, incl_trans])

/-- The inverse system of finite total cochain complexes. -/
def cochainTower : ℕᵒᵖ ⥤ (SimplicialObject C)ᵒᵖ ⥤ Cx.{w} where
  obj n := cochains P n.unop
  map f := restriction P (leOfHom f.unop)
  map_id i := restriction_refl P i.unop
  map_comp f g := (restriction_trans P (leOfHom g.unop) (leOfHom f.unop)).symm

end StackMHS.Descent.SimplicialCell
