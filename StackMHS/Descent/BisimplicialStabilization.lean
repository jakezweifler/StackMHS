module

public import StackMHS.Descent.Transpose
public import StackMHS.Descent.BisimplicialBetti

/-!
# Stability under enlarging bisimplicial rectangles

For cochains bounded below by b, restriction from a larger rectangle
to an (n,m)-rectangle induces an isomorphism in degrees a < min(n,m)+b.
The proof takes the outer total first, then uses dévissage of inner
restriction along the three diagonals meeting degree a. The inclusions
are natural and commute with signed transposition and augmentation.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe u v w
namespace StackMHS.Descent.Bisimplicial

open SimplicialCell (index incl_spot inclusion stableLevel stableLevel_le)

variable {C : Type u} [Category.{v} C]
    {n m n' m' n'' m'' : ℕ} (Y : SimplicialObject (SimplicialObject C))

/-- Increase the outer cutoff. -/
def outer (h : n ≤ n') (m : ℕ) : obj n m Y ⟶ obj n' m Y :=
  Totalization.map (SimplicialCell.functor C m) (SimplicialCell.incl Y h)

/-- Increase the inner cutoff. -/
def inner (n : ℕ) (k : m ≤ m') : obj n m Y ⟶ obj n m' Y :=
  Totalization.mapTrans (SimplicialCell.obj n Y) (inclusion C k)

/-- Increase both cutoffs. -/
def incl (h : n ≤ n') (k : m ≤ m') : obj n m Y ⟶ obj n' m' Y :=
  outer Y h m ≫ inner Y n' k

theorem outer_row (h : n ≤ n') (i : Fin (n+1)) (j : Fin (m+1)) :
    (outer Y h m).Row ⟨i,j⟩ ⟨index h i,j⟩ (of (𝟙 _)) := by
  constructor
  · unfold outer
    erw [Totalization.map_f, Totalization.block, (incl_spot Y h i).toRow.eq,
      Totalization.evaluate_of, (SimplicialCell.functor C m).map_id]
    exact (Cell.Hom.Row.id (A := SimplicialCell.obj m (Y _⦋i.val⦌)) j).eq
  · rintro ⟨l,r⟩ hne
    unfold outer
    erw [Totalization.map_f, Totalization.block]
    by_cases e : l = index h i
    · subst l
      erw [(incl_spot Y h i).toRow.eq, Totalization.evaluate_of, (SimplicialCell.functor C m).map_id]
      exact (Cell.Hom.Row.id (A := SimplicialCell.obj m (Y _⦋i.val⦌)) j).off _ (fun e => hne (congrArg (Sigma.mk _) e))
    · erw [(incl_spot Y h i).toRow.off _ e, map_zero, Cell.zero_f]

theorem inner_row (k : m ≤ m') (i : Fin (n+1)) (j : Fin (m+1)) :
    (inner Y n k).Row ⟨i,j⟩ ⟨i,index k j⟩ (of (𝟙 _)) := by
  constructor
  · unfold inner
    erw [Totalization.mapTrans_f, Totalization.diag_self]
    exact (incl_spot (Y _⦋i.val⦌) k j).toRow.eq
  · rintro ⟨l,r⟩ hne
    by_cases e : l = i
    · subst l
      unfold inner
      erw [Totalization.mapTrans_f, Totalization.diag_self]
      exact (incl_spot (Y _⦋i.val⦌) k j).toRow.off _ (fun e => hne (congrArg (Sigma.mk _) e))
    · exact Totalization.diag_off (A := SimplicialCell.obj n Y) (inclusion C k) (Ne.symm e) j r

theorem incl_row (h : n ≤ n') (k : m ≤ m') (i : Fin (n+1)) (j : Fin (m+1)) :
    (incl Y h k).Row ⟨i,j⟩ ⟨index h i,index k j⟩ (of (𝟙 _)) := by
  have e := (outer_row Y h i j).comp (inner_row Y k (index h i) j)
  erw [id_comp] at e
  exact e

@[simp] theorem incl_refl (n m : ℕ) : incl Y (le_refl n) (le_refl m) = 𝟙 _ :=
  Cell.Hom.ext fun i j => (incl_row Y _ _ i.1 i.2).unique (Cell.Hom.Row.id i) j

@[simp] theorem incl_trans (h : n ≤ n') (k : m ≤ m') (h' : n' ≤ n'') (k' : m' ≤ m'') :
    incl Y h k ≫ incl Y h' k' = incl Y (h.trans h') (k.trans k') := by
  apply Cell.Hom.ext
  rintro ⟨i,j⟩ z
  have e := (incl_row Y h k i j).comp (incl_row Y h' k' (index h i) (index k j))
  erw [id_comp] at e
  exact e.unique (incl_row Y _ _ i j) z

theorem incl_natural {Y Z : SimplicialObject (SimplicialObject C)} (f : Y ⟶ Z)
    (h : n ≤ n') (k : m ≤ m') :
    map n m f ≫ incl Z h k = incl Y h k ≫ map n' m' f := by
  apply Cell.Hom.ext
  rintro ⟨i,j⟩ z
  have e := (map_row n m f i j).comp (incl_row Z h k i j)
  have e' := (incl_row Y h k i j).comp (map_row n' m' f (index h i) (index k j))
  erw [comp_id] at e
  erw [id_comp] at e'
  exact e.unique e' z

theorem incl_transpose (h : n ≤ n') (k : m ≤ m') :
    incl Y h k ≫ (transpose n' m' Y).hom =
      (transpose n m Y).hom ≫ incl Y.flip k h := by
  apply Cell.Hom.ext
  rintro ⟨i,j⟩ z
  have e := (incl_row Y h k i j).comp (transpose_hom_row n' m' Y (index h i) (index k j))
  have e' := (transpose_hom_row n m Y i j).comp (incl_row Y.flip k h j i)
  erw [id_comp] at e
  erw [comp_id] at e'
  exact e.unique e' z

theorem incl_augmentation (X : SimplicialObject (SimplicialObject.Augmented C))
    (h : n ≤ n') (k : m ≤ m') :
    incl (X ⋙ drop) h k ≫ augmentation X n' m' =
      augmentation X n m ≫ SimplicialCell.incl (X ⋙ point) h := by
  apply Cell.Hom.ext
  rintro ⟨i,j⟩ z
  have e := (incl_row (X ⋙ drop) h k i j).comp
    (augmentation_row n' m' X (index h i) (index k j))
  have e' := (augmentation_row n m X i j).comp (incl_spot (X ⋙ point) h i).toRow
  have a := congrArg (fun g => g.f j ()) (SimplicialCell.incl_augmentation (X _⦋i.val⦌) k)
  erw [(incl_spot (X _⦋i.val⦌).left k j).toRow.comp_entry, id_comp] at a
  erw [id_comp, a] at e
  erw [comp_id] at e'
  exact e.unique e' z

section Cohomology

variable (P : Cᵒᵖ ⥤ Cx.{w}) {a b : ℤ}
    (hP : ∀ i j : ℕ, (P.obj (op ((Y _⦋i⦌) _⦋j⦌))).IsGE b)

include hP in
theorem rows_ge (i m : ℕ) : ((SimplicialCell.obj m (Y _⦋i⦌)).coh P).IsGE b := by
  apply Cell.coh_isGE
  intro j q hq
  change q < b - j.val at hq
  exact hP i j.val q (by omega)

include hP in
theorem bijective_outer (h : n ≤ n') (m : ℕ) (ha : a < (n : ℤ) + b) :
    Function.Bijective ((Cell.pull P (outer Y h m)).H a) := by
  let F := SimplicialCell.functor C m
  let e := Totalization.expandIso F P
  have h₁ := SimplicialCell.bijective_pull_H (Totalization.iter F P) Y
    (fun i => rows_ge Y P hP i m) h ha
  have h₂ := congrArg (fun f => Cx.Hom.H f a)
    (Totalization.expandIso_natural F P (SimplicialCell.incl Y h))
  rw [Cx.comp_H, Cx.comp_H] at h₂
  have hb : Function.Bijective
      (((e (SimplicialCell.obj n Y)).hom.H a).comp
        ((Cell.pull (Totalization.iter F P) (SimplicialCell.incl Y h)).H a)) :=
    (Cx.iso_qiso (e _) a).comp h₁
  erw [h₂] at hb
  exact (Function.Bijective.of_comp_iff _
    (Cx.iso_qiso (e (SimplicialCell.obj n' Y)) a)).mp hb

include hP in
theorem bijective_inner (n : ℕ) (k : m ≤ m') (ha : a < (m : ℤ) + b) :
    Function.Bijective ((Cell.pull P (inner Y n k)).H a) := by
  apply Totalization.bijective_pull_mapTrans P (SimplicialCell.obj n Y) (inclusion C k) a
  · intro i
    exact (SimplicialCell.bijective_pull_H P (Y _⦋i.val⦌) (hP i.val) k
      (a := a - 1 - i.val) (by omega)).2
  · intro i
    exact SimplicialCell.bijective_pull_H P (Y _⦋i.val⦌) (hP i.val) k
      (a := a - i.val) (by omega)
  · intro i
    exact SimplicialCell.injective_pull_H P (Y _⦋i.val⦌) (hP i.val) k
      (a := a + 1 - i.val) (by omega)

include hP in
/-- Rectangular stabilization for any bounded-below cochain realization. -/
theorem bijective_pull_incl (h : n ≤ n') (k : m ≤ m')
    (ha : a < (n : ℤ) + b) (ha' : a < (m : ℤ) + b) :
    Function.Bijective ((Cell.pull P (incl Y h k)).H a) := by
  rw [incl, Cell.pull_comp, Cx.comp_H]
  exact (bijective_outer Y P hP h m ha).comp (bijective_inner Y P hP n' k ha')

end Cohomology

section Betti

open OAI.NumberTheory.Transcendence.Betti

variable (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] {a : ℤ} (Y : SimplicialObject (SimplicialObject C))

/-- Any sufficiently large rectangle computes the cohomology of the stable square. -/
def compareS (ha : a < (n : ℤ)) (ha' : a < (m : ℤ)) :
    (obj n m Y).HS F R a ≃ₗ[R] HS F R Y a :=
  let h : stableLevel 0 a ≤ n := stableLevel_le.mpr (by omega)
  let k : stableLevel 0 a ≤ m := stableLevel_le.mpr (by omega)
  LinearEquiv.ofBijective (Cell.pullS F R a (incl Y h k))
    (bijective_pull_incl Y (via F R)
      (fun i => SimplicialBetti.via_nonnegative F R (Y _⦋i⦌)) h k
      (stableLevel_le.mp le_rfl) (stableLevel_le.mp le_rfl))

theorem compareS_apply (ha : a < (n : ℤ)) (ha' : a < (m : ℤ))
    (x : (obj n m Y).HS F R a) :
    compareS F R Y ha ha' x =
      Cell.pullS F R a (incl Y (show stableLevel 0 a ≤ n from stableLevel_le.mpr (by omega))
        (show stableLevel 0 a ≤ m from stableLevel_le.mpr (by omega))) x := rfl

theorem compareS_natural {Y Z : SimplicialObject (SimplicialObject C)} (f : Y ⟶ Z)
    (ha : a < (n : ℤ)) (ha' : a < (m : ℤ)) (x : (obj n m Z).HS F R a) :
    pullS F R a f (compareS F R Z ha ha' x) =
      compareS F R Y ha ha' (Cell.pullS F R a (map n m f) x) := by
  rw [pullS, compareS_apply, compareS_apply, ← Cell.pullS_comp_apply,
    ← Cell.pullS_comp_apply, incl_natural]

theorem compareS_trans (h : n ≤ n') (k : m ≤ m')
    (ha : a < (n : ℤ)) (ha' : a < (m : ℤ)) (x : (obj n' m' Y).HS F R a) :
    compareS F R Y ha ha' (Cell.pullS F R a (incl Y h k) x) =
      compareS F R Y (show a < (n' : ℤ) by omega) (show a < (m' : ℤ) by omega) x := by
  rw [compareS_apply, compareS_apply, ← Cell.pullS_comp_apply, incl_trans]

theorem compareS_comparisonS (X : SimplicialObject (SimplicialObject.Augmented C))
    (ha : a < (n : ℤ)) (ha' : a < (m : ℤ))
    (x : (SimplicialCell.obj n (X ⋙ point)).HS F R a) :
    compareS F R (X ⋙ drop) ha ha' (Cell.pullS F R a (augmentation X n m) x) =
      comparisonS F R a X (SimplicialBetti.compareS F R (X ⋙ point) ha x) := by
  rw [comparisonS, compareS_apply, SimplicialBetti.compareS_apply,
    ← Cell.pullS_comp_apply, ← Cell.pullS_comp_apply, incl_augmentation]

end Betti

end StackMHS.Descent.Bisimplicial
