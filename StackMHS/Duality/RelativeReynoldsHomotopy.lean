module

public import StackMHS.Descent.Homotopy

/-!
# The two restrictions of a relative vertex class

An edge supplies a natural chain homotopy between the two maps from a
vertex, at every finite cutoff containing degree one. Its negative on the
shifted summand gives the relative homotopy on cones.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open scoped Simplicial

namespace StackMHS.Descent

universe u v
variable {C : Type u} [Category.{v} C]

/-- Compatible homotopies on a square induce a homotopy on the formal cones. -/
def CellHomotopy.cone {A B D E : Cell C} {f : A ⟶ D} {g : B ⟶ E}
    {a a' : A ⟶ B} {d d' : D ⟶ E} (w : a ≫ g = f ≫ d) (w' : a' ≫ g = f ≫ d')
    (s : CellHomotopy a a') (t : CellHomotopy d d')
    (compat : ∀ i k, (∑ j, ZArrow.comp (s.s i j) (g.f j k)) =
      ∑ j, ZArrow.comp (f.f i j) (t.s j k)) :
    CellHomotopy (Cell.coneMap f g a d w) (Cell.coneMap f g a' d' w') where
  s := Sum.rec (fun i => Sum.rec (fun j => -s.s i j) (fun _ => 0))
    (fun i => Sum.rec (fun _ => 0) (t.s i))
  degree := by
    rintro (i|i) (j|j) h
    · simp only [Cell.cone_deg_inl] at h
      exact neg_eq_zero.mpr (s.degree i j (by omega))
    · rfl
    · rfl
    · exact t.degree i j h
  equation := by
    rintro (i|i) (k|k) <;> simp [Fintype.sum_sum_type]
    · exact s.equation i k
    · rw [compat, neg_add_cancel]
    · exact t.equation i k

namespace SimplicialCell

variable {X Y : SimplicialObject C} (n : ℕ)

def fromVertex (X : SimplicialObject C) : Cell.single (X _⦋0⦌) ⟶ obj n X :=
  (zeroIso X).hom ≫ incl X (Nat.zero_le n)

@[reassoc] theorem fromVertex_natural (f : X ⟶ Y) :
    fromVertex n X ≫ map n f = Cell.singleMap (f.app (op ⦋0⦌)) ≫ fromVertex n Y := by
  rw [fromVertex, fromVertex, Category.assoc, ← incl_natural, ← Category.assoc,
    zeroIso_natural, Category.assoc]

@[reassoc] theorem fromVertex_incl (X : SimplicialObject C) {m : ℕ} (h : n ≤ m) :
    fromVertex n X ≫ incl X h = fromVertex m X := by
  rw [fromVertex, fromVertex, Category.assoc, incl_trans]

theorem fromVertex_face (X : SimplicialObject C) (j : Fin 2) :
    Cell.Hom.Row (Cell.singleMap (X.δ j) ≫ fromVertex n X) () (0 : Fin (n+1))
      (FreeAddCommGroup.of (X.δ j)) := by
  have h := (zeroIso_hom_row X).comp (incl_spot X (Nat.zero_le n) 0).toRow
  have u : Cell.Hom.Row (Cell.singleMap (X.δ j)) () ()
      (FreeAddCommGroup.of (X.δ j)) :=
    ⟨rfl, fun k hk => (hk (Subsingleton.elim (show Unit from k) ())).elim⟩
  erw [ZArrow.id_comp] at h
  have t := u.comp h
  erw [ZArrow.comp_id] at t
  exact t

/-- An edge joins the images of its two vertices. -/
def faceHomotopy (X : SimplicialObject C) :
    CellHomotopy (Cell.singleMap (X.δ (0 : Fin 2)) ≫ fromVertex (n+1) X)
      (Cell.singleMap (X.δ (1 : Fin 2)) ≫ fromVertex (n+1) X) where
  s _ k := ZArrow.delta (obj (n+1) X).X (1 : Fin (n+2)) k
  degree := by
    intro i k h
    apply ZArrow.delta_of_ne
    rintro rfl
    exact h rfl
  equation := by
    intro i k
    cases i
    erw [ZArrow.delta_comp _ (fun j => (obj (n+1) X).d j k) (1 : Fin (n+2))]
    erw [Fintype.sum_eq_single () (fun j hj => (hj (Subsingleton.elim j ())).elim),
      Cell.single_d, ZArrow.zero_comp, add_zero]
    by_cases hk : k = (0 : Fin (n+2))
    · subst k
      rw [(fromVertex_face (n+1) X 0).eq, (fromVertex_face (n+1) X 1).eq]
      exact boundary_one X
    · rw [(fromVertex_face (n+1) X 0).off _ hk, (fromVertex_face (n+1) X 1).off _ hk, sub_zero]
      change Fin (n+2) at k
      exact boundary_zero X 1 k.val (fun e => hk (Fin.ext (show k.val = 0 by omega)))

theorem faceHomotopy_natural (f : X ⟶ Y) (i k) :
    (∑ j, ZArrow.comp ((faceHomotopy n X).s i j) ((map (n+1) f).f j k)) =
      ∑ j, ZArrow.comp ((Cell.singleMap (f.app (op ⦋1⦌))).f i j) ((faceHomotopy n Y).s j k) := by
  cases i
  unfold faceHomotopy
  erw [ZArrow.delta_comp _ (fun j => (map (n+1) f).f j k) (1 : Fin (n+2)),
    Fintype.sum_eq_single () (fun j hj => (hj (Subsingleton.elim j ())).elim)]
  exact (map_row (n+1) f 1).entry k

end SimplicialCell
end StackMHS.Descent
