module

public import StackMHS.Descent.Horizontal
public import StackMHS.Descent.CechZero

/-!
# Horizontal exactness for singular cochains on a Čech nerve

A singular simplex of a Čech level is a tuple of lifts of one simplex
of the base. Insert a chosen lift of that base simplex as the first
coordinate. This operation commutes with the other Čech faces. It need
not respect singular faces, and it is only used to contract individual
horizontal rows. No topological hypotheses on the map are needed.

See also mathlib's `Arrow.AugmentedCechNerve.ExtraDegeneracy.s` for the
analogous construction when a single global section exists.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped Simplicial

namespace StackMHS.Descent.CechRows
open CechZero SimplicialCell

variable {E B A : TopCat.{0}} (p : E ⟶ B)

/-- A chosen lift whenever a map to the base admits one. -/
def chooseLift (u : A ⟶ B) (h : ∃ v, v ≫ p = u) : A ⟶ E := h.choose

theorem chooseLift_comp (u : A ⟶ B) (h : ∃ v, v ≫ p = u) :
    chooseLift p u h ≫ p = u := h.choose_spec

theorem hasLift {n : ℕ} (x : A ⟶ (nerve p) _⦋n⦌) :
    ∃ v, v ≫ p = x ≫ base p n :=
  ⟨x ≫ proj p n 0, by rw [Category.assoc, proj_comp]⟩

/-- Prepend the chosen lift, depending only on the common composite to B. -/
def prepend {n : ℕ} (x : A ⟶ (nerve p) _⦋n⦌) : A ⟶ (nerve p) _⦋n+1⦌ :=
  WidePullback.lift (objs := fun _ : Fin (n+2) => E) (arrows := fun _ => p)
    (x ≫ base p n)
    (Fin.cases (chooseLift p _ (hasLift p x)) (fun i => x ≫ proj p n i)) (by
      intro i
      cases i using Fin.cases with
      | zero => exact chooseLift_comp p _ _
      | succ i =>
        change (x ≫ proj p n i) ≫ p = _
        rw [Category.assoc, proj_comp])

theorem prepend_base {n : ℕ} (x : A ⟶ (nerve p) _⦋n⦌) :
    prepend p x ≫ base p (n+1) = x ≫ base p n :=
  WidePullback.lift_base ..

theorem prepend_proj_zero {n : ℕ} (x : A ⟶ (nerve p) _⦋n⦌) :
    prepend p x ≫ proj p (n+1) 0 = chooseLift p _ (hasLift p x) :=
  WidePullback.lift_π _ _ _ _ 0

theorem prepend_proj_succ {n : ℕ} (x : A ⟶ (nerve p) _⦋n⦌) (i : Fin (n+1)) :
    prepend p x ≫ proj p (n+1) i.succ = x ≫ proj p n i :=
  WidePullback.lift_π _ _ _ _ i.succ

theorem face_base_all {n : ℕ} (i : Fin (n+2)) :
    (nerve p).δ i ≫ base p n = base p (n+1) :=
  WidePullback.lift_base ..

theorem face_proj_all {n : ℕ} (i : Fin (n+2)) (j : Fin (n+1)) :
    (nerve p).δ i ≫ proj p n j = proj p (n+1) (i.succAbove j) :=
  WidePullback.lift_π _ _ _ _ j

@[simp] theorem prepend_face_zero {n : ℕ} (x : A ⟶ (nerve p) _⦋n⦌) :
    prepend p x ≫ (nerve p).δ 0 = x := by
  refine WidePullback.hom_ext (objs := fun _ : Fin (n+1) => E) (fun _ => p) _ _ ?_ ?_
  · intro i
    change _ ≫ proj p n i = _
    rw [Category.assoc, face_proj_all, Fin.succAbove_zero, prepend_proj_succ]
  · change _ ≫ base p n = _
    rw [Category.assoc, face_base_all, prepend_base]

theorem prepend_face_succ {n : ℕ} (x : A ⟶ (nerve p) _⦋n+1⦌) (i : Fin (n+2)) :
    prepend p x ≫ (nerve p).δ i.succ = prepend p (x ≫ (nerve p).δ i) := by
  refine WidePullback.hom_ext (objs := fun _ : Fin (n+2) => E) (fun _ => p) _ _ ?_ ?_
  · intro j
    change _ ≫ proj p (n+1) j = _ ≫ proj p (n+1) j
    rw [Category.assoc, face_proj_all]
    cases j using Fin.cases with
    | zero =>
      rw [Fin.succ_succAbove_zero, prepend_proj_zero, prepend_proj_zero]
      congr 1
      rw [Category.assoc, face_base_all]
    | succ j =>
      rw [Fin.succ_succAbove_succ, prepend_proj_succ, prepend_proj_succ, Category.assoc,
        face_proj_all]
  · change _ ≫ base p (n+1) = _ ≫ base p (n+1)
    rw [Category.assoc, face_base_all, prepend_base, prepend_base, Category.assoc, face_base_all]

theorem prepend_face_one (x : A ⟶ (nerve p) _⦋0⦌) :
    prepend p x ≫ (nerve p).δ (1 : Fin 2) =
      chooseLift p _ (hasLift p x) ≫ CechZero.vertex p := by
  apply vertex_ext
  have h : CechZero.vertex p ≫ proj p 0 0 = 𝟙 E := WidePullback.lift_π _ _ _ _ _
  rw [Category.assoc, face_proj_all, Fin.one_succAbove_zero, prepend_proj_zero,
    Category.assoc, h, Category.comp_id]

variable {R : Type} [AddCommGroup R]

/-- In Čech degree zero choose the value on a lift, extending by zero
off the set of liftable simplices. -/
theorem row_zero (c : (A ⟶ (nerve p) _⦋0⦌) → R)
    (hc : ∀ x : A ⟶ (nerve p) _⦋1⦌,
      (altSum fun i : Fin 2 => c (x ≫ (nerve p).δ i)) = 0) :
    ∃ g : (A ⟶ B) → R, ∀ x, g (x ≫ base p 0) = c x := by
  classical
  refine ⟨fun u => if h : ∃ v, v ≫ p = u then
    c (chooseLift p u h ≫ CechZero.vertex p) else 0, fun x => ?_⟩
  simp only [dite_eq_left (hasLift p x)]
  have h := hc (prepend p x)
  rw [altSum_succ] at h
  simp only [prepend_face_zero, altSum, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
    Fin.succ_zero_eq_one, prepend_face_one, sub_eq_zero] at h
  exact h.symm

/-- In positive Čech degree precomposing with the chosen insertion is a
primitive for each horizontal cocycle. -/
theorem row_succ (j : ℕ) (c : (A ⟶ (nerve p) _⦋j+1⦌) → R)
    (hc : ∀ x : A ⟶ (nerve p) _⦋j+2⦌,
      (altSum fun i : Fin (j+3) => c (x ≫ (nerve p).δ i)) = 0) :
    ∃ g : (A ⟶ (nerve p) _⦋j⦌) → R, ∀ x : A ⟶ (nerve p) _⦋j+1⦌,
      (altSum fun i : Fin (j+2) => g (x ≫ (nerve p).δ i)) = c x := by
  refine ⟨fun y => c (prepend p y), fun x => ?_⟩
  have h := hc (prepend p x)
  rw [altSum_succ, prepend_face_zero, sub_eq_zero] at h
  simp only [prepend_face_succ] at h
  exact h.symm

/-- Evaluate a singular cochain on a morphism from the standard simplex. -/
def onSimplex (R : Type) [AddCommGroup R] (q : ℕ) (T : TopCat.{0}) :
    (cochain R T).E q ≃+ ((TopCat.of (simplex q) ⟶ T) → R) where
  toFun c s := Betti.eval q rfl c s.hom
  invFun g := (Betti.eval q rfl).symm (fun s => g (TopCat.ofHom s))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

abbrev diagram := (Arrow.mk p).augmentedCechNerve

abbrev singular (R : Type) [AddCommGroup R] := via (𝟭 TopCat) R

theorem onSimplex_horizontal (j q : ℕ)
    (c : (column (singular R) (diagram p) j).E q)
    (x : TopCat.of (simplex q) ⟶ (nerve p) _⦋j+1⦌) :
    onSimplex R q _ ((horizontal (singular R) (diagram p) j).f q c) x =
      altSum fun i : Fin (j+2) => onSimplex R q _ c (x ≫ (nerve p).δ i) := by
  erw [horizontal, boundary_succ, ZArrow.act_sum_apply, map_sum, Finset.sum_apply, altSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ZArrow.act_of]
  rfl

theorem onSimplex_edge (q : ℕ) (c : (cochain R B).E q)
    (x : TopCat.of (simplex q) ⟶ (nerve p) _⦋0⦌) :
    onSimplex R q _ ((edge (singular R) (diagram p)).f q c) x =
      onSimplex R q _ c (x ≫ base p 0) := rfl

/-- Exact horizontal rows for every simplicial Čech nerve of spaces. No
lift is required for a base simplex outside the image of the augmentation. -/
theorem rowExact (R : Type) [AddCommGroup R] :
    RowExact (singular R) (diagram p) where
  first q c hc := by
    cases q with
    | negSucc k => exact ⟨0, (Betti.isGE (A := R) (X := (nerve p) _⦋0⦌) _ (by omega)).elim _ _⟩
    | ofNat q =>
      obtain ⟨g, hg⟩ := row_zero p (onSimplex R q _ c) (fun x => by
        erw [← onSimplex_horizontal p 0 q c x, hc, map_zero]
        rfl)
      refine ⟨(onSimplex R q B).symm g, (onSimplex R q _).injective ?_⟩
      funext x
      erw [onSimplex_edge, AddEquiv.apply_symm_apply]
      exact hg x
  next j q c hc := by
    cases q with
    | negSucc k => exact ⟨0, (Betti.isGE (A := R) (X := (nerve p) _⦋j+1⦌) _ (by omega)).elim _ _⟩
    | ofNat q =>
      obtain ⟨g, hg⟩ := row_succ p j (onSimplex R q _ c) (fun x => by
        erw [← onSimplex_horizontal p (j+1) q c x, hc, map_zero]
        rfl)
      refine ⟨(onSimplex R q ((nerve p) _⦋j⦌)).symm g, (onSimplex R q _).injective ?_⟩
      funext x
      erw [onSimplex_horizontal]
      exact hg x

end StackMHS.Descent.CechRows
