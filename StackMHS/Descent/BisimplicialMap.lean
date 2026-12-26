module

public import StackMHS.Descent.Trisimplicial
public import StackMHS.Descent.BisimplicialStabilization
public import StackMHS.Descent.RelativeCech

/-!
# Row and column comparison for bisimplicial cohomology

A map inducing isomorphisms on stable cohomology in every row induces
isomorphisms on stable cohomology of the total object. A cutoff through
a+2 is enough to check the three diagonals in degree a. Restricting back
to the stable square and applying signed transposition gives the result
for columns as well.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open OAI.NumberTheory.Transcendence.ZArrow
open StackMHS.Descent.SimplicialCell (stableLevel stableLevel_le)
open scoped Simplicial

universe u v

namespace StackMHS.Descent.Bisimplicial

open RelativeCech (arrows)

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)

theorem bijective_map_of_stable {X Y : SimplicialObject C} (f : X ⟶ Y)
    {n : ℕ} (ha : a < (n : ℤ)) (h : Function.Bijective (SimplicialBetti.pullS F R a f)) :
    Function.Bijective (Cell.pullS F R a (SimplicialCell.map n f)) := by
  apply ((SimplicialBetti.compareS F R X ha).bijective.of_comp_iff' _).mp
  rw [← show (SimplicialBetti.pullS F R a f) ∘ (SimplicialBetti.compareS F R Y ha) =
      (SimplicialBetti.compareS F R X ha) ∘
        (Cell.pullS F R a (SimplicialCell.map n f)) from
      funext (SimplicialBetti.compareS_natural F R ha f)]
  exact h.comp (SimplicialBetti.compareS F R Y ha).bijective

variable {Y Z : SimplicialObject (SimplicialObject C)} (f : Y ⟶ Z)

/-- The cell map of the universal arrow in the inner direction. -/
def rowMap (C : Type u) [Category.{v} C] (m : ℕ) :
    Arrow.leftFunc ⋙ SimplicialCell.functor C m ⟶
    Arrow.rightFunc ⋙ SimplicialCell.functor C m :=
  Functor.whiskerRight Arrow.leftToRight _

/-- Identifying the two individual rows functorially transports the
bisimplicial pullback to the map of totalizations. -/
theorem map_eq_rowMap (n m : ℕ) :
    map n m f =
      (precompIso Arrow.leftFunc (SimplicialCell.functor C m) (arrows f) n).hom ≫
      Totalization.mapTrans (SimplicialCell.obj n (arrows f)) (rowMap C m) ≫
      (precompIso Arrow.rightFunc (SimplicialCell.functor C m) (arrows f) n).inv := by
  apply Cell.Hom.ext
  rintro ⟨i,j⟩ k
  have h := (precompIso_hom_row Arrow.leftFunc (SimplicialCell.functor C m)
    (arrows f) n ⟨i,j⟩).comp
      ((Totalization.mapTrans_row (A := SimplicialCell.obj n (arrows f)) (i := i)
        (rowMap C m) (SimplicialCell.map_row m (f.app (op ⦋i.val⦌)) j)).comp
          (precompIso_inv_row Arrow.rightFunc (SimplicialCell.functor C m)
            (arrows f) n ⟨i,j⟩))
  erw [id_comp, comp_id] at h
  exact (map_row n m f i j).unique h k

private theorem bijective_conjugate {A B D E : Cell C} (u : A ≅ B) (g : B ⟶ D) (v : E ≅ D)
    (h : Function.Bijective (Cell.pullS F R a g)) :
    Function.Bijective (Cell.pullS F R a (u.hom ≫ g ≫ v.inv)) := by
  rw [Cell.pullS_comp, Cell.pullS_comp]
  exact (Cell.pullS_bijective_of_isIso F R a u.hom).comp
    (h.comp (Cell.pullS_bijective_of_isIso F R a v.inv))

/-- Three diagonals of row isomorphisms suffice for a finite rectangle. -/
private theorem bijective_trans_of_rows {n m : ℕ} (ha : a + 1 < (m : ℤ))
    (h : ∀ i : Fin (n+1), ∀ q : ℤ, a - 1 - i.val ≤ q → q ≤ a + 1 - i.val →
      Function.Bijective (SimplicialBetti.pullS F R q (f.app (op ⦋i.val⦌)))) :
    Function.Bijective (Cell.pullS F R a
      (Totalization.mapTrans (SimplicialCell.obj n (arrows f)) (rowMap C m))) := by
    apply Totalization.bijective_pull_mapTrans (via F R) (SimplicialCell.obj n (arrows f))
      (rowMap C m) a
    · intro i
      exact (bijective_map_of_stable F R (a - 1 - i.val) (f.app (op ⦋i.val⦌))
        (n := m) (by omega) (h i _ le_rfl (by omega))).2
    · intro i
      exact bijective_map_of_stable F R (a - i.val) (f.app (op ⦋i.val⦌))
        (n := m) (by omega) (h i _ (by omega) (by omega))
    · intro i
      exact (bijective_map_of_stable F R (a + 1 - i.val) (f.app (op ⦋i.val⦌))
        (n := m) (by omega) (h i _ (by omega) le_rfl)).1

private theorem bijective_of_eq {A B D E : Cell C} (u : A ≅ B) (g : B ⟶ D) (v : E ≅ D)
    (p : A ⟶ E) (e : p = u.hom ≫ g ≫ v.inv)
    (h : Function.Bijective (Cell.pullS F R a g)) :
    Function.Bijective (Cell.pullS F R a p) := by
  rw [e]
  exact bijective_conjugate F R a u g v h

/-- Three diagonals of row isomorphisms suffice for a finite rectangle. -/
theorem bijective_map_of_rows {n m : ℕ} (ha : a + 1 < (m : ℤ))
    (h : ∀ i : Fin (n+1), ∀ q : ℤ, a - 1 - i.val ≤ q → q ≤ a + 1 - i.val →
      Function.Bijective (SimplicialBetti.pullS F R q (f.app (op ⦋i.val⦌)))) :
    Function.Bijective (Cell.pullS F R a (map n m f)) := by
  exact bijective_of_eq F R a
    (precompIso Arrow.leftFunc (SimplicialCell.functor C m) (arrows f) n)
    (Totalization.mapTrans (SimplicialCell.obj n (arrows f)) (rowMap C m))
    (precompIso Arrow.rightFunc (SimplicialCell.functor C m) (arrows f) n)
    (map n m f) (map_eq_rowMap f n m) (bijective_trans_of_rows F R a f ha h)

/-- Stable row isomorphisms give an isomorphism on stable total cohomology. -/
theorem bijective_pullS_of_rows
    (h : ∀ i : ℕ, ∀ q : ℤ, Function.Bijective (SimplicialBetti.pullS F R q (f.app (op ⦋i⦌)))) :
    Function.Bijective (pullS F R a f) := by
  let n := stableLevel 0 (a+1)
  have hn : a + 1 < (n : ℤ) := by
    simpa using (stableLevel_le (b := 0) (a := a+1) |>.mp (le_refl _))
  have ha : a < (n : ℤ) := by omega
  apply (Function.Bijective.of_comp_iff _ (compareS F R Z ha ha).bijective).mp
  rw [show (pullS F R a f) ∘ (compareS F R Z ha ha) =
      (compareS F R Y ha ha) ∘ (Cell.pullS F R a (map n n f)) from
      funext (compareS_natural F R f ha ha)]
  exact (compareS F R Y ha ha).bijective.comp
    (bijective_map_of_rows F R a f hn (fun i q _ _ => h i.val q))

/-- Stable column isomorphisms give an isomorphism on stable total cohomology. -/
theorem bijective_pullS_of_columns
    (h : ∀ j : ℕ, ∀ q : ℤ, Function.Bijective
      (SimplicialBetti.pullS F R q (((flipFunctor _ _ _).map f).app (op ⦋j⦌)))) :
    Function.Bijective (pullS F R a f) := by
  let n := stableLevel 0 a
  have hb := bijective_pullS_of_rows F R a ((flipFunctor _ _ _).map f) h
  have hh : Function.Bijective (Cell.pullS F R a (map n n f ≫ (transpose n n Z).hom)) := by
    rw [transpose_natural, Cell.pullS_comp]
    exact (Cell.pullS_bijective_of_isIso F R a (transpose n n Y).hom).comp hb
  rw [Cell.pullS_comp] at hh
  exact (Function.Bijective.of_comp_iff (pullS F R a f)
    (Cell.pullS_bijective_of_isIso F R a (transpose n n Z).hom)).mp hh

end StackMHS.Descent.Bisimplicial
