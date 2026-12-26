module

public import StackMHS.Descent.Truncation
public import StackMHS.Hodge.Cx.QisoLE
public import StackMHS.Betti.Cell.CohNat

/-!
# Stabilization of simplicial cohomology in each degree

Let a presheaf of cochain complexes vanish in degrees below b on a simplicial
diagram. Levels strictly above n then contribute nothing in total degree ≤ n+b.
Consequently restriction from a longer truncation is injective on cohomology
through n+b and bijective through n+b−1. The extra level compared to cochains
is needed to check closedness. This is a finite calculation and does not
assume any cohomological descent theorem.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open scoped Simplicial

universe v u w

namespace StackMHS.Descent.SimplicialCell

variable {C : Type u} [Category.{v} C] {n m k : ℕ} {a b : ℤ}
variable (P : Cᵒᵖ ⥤ Cx.{w}) (X : SimplicialObject C)

/-- Extend a single total cochain by zero above the old cutoff. This formula
only applies degree by degree, since the upper coboundary can change. -/
def extend (_h : n ≤ m) (x : ((obj n X).coh P).E a) : ((obj m X).coh P).E a where
  val j q := if hj : j.val < n + 1 then x.val ⟨j.val, hj⟩ q else 0
  supp j q hq := by
    split
    · exact x.supp _ _ hq
    · rfl

theorem pull_extend (h : n ≤ m) (x : ((obj n X).coh P).E a) :
    (Cell.pull P (incl X h)).f a (extend P X h x) = x := by
  apply Cell.coh_ext
  intro i q
  rw [val_pull_incl]
  change (if hi : i.val < n + 1 then x.val ⟨i.val, hi⟩ q else 0) = x.val i q
  rw [dite_eq_left i.isLt]
  rfl

theorem surjective_pull_f (h : n ≤ m) (a : ℤ) :
    Function.Surjective ((Cell.pull P (incl X h)).f a) :=
  fun x => ⟨extend P X h x, pull_extend P X h x⟩

variable (hP : ∀ j : ℕ, (P.obj (op (X _⦋j⦌))).IsGE b)

include hP in
/-- No component above n survives in total degree ≤ n+b. -/
theorem injective_pull_f (h : n ≤ m) (ha : a ≤ (n : ℤ) + b) :
    Function.Injective ((Cell.pull P (incl X h)).f a) := by
  intro x y e
  apply Cell.coh_ext
  intro j q
  by_cases hj : j.val < n + 1
  · obtain ⟨i, rfl⟩ : ∃ i, index h i = j := ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
    rw [← val_pull_incl P X h x i q, ← val_pull_incl P X h y i q, e]
  by_cases hq : q < b
  · exact (hP j.val q hq).elim _ _
  have hs : (obj m X).deg j + q ≠ a := by
    change (j.val : ℤ) + q ≠ a
    omega
  rw [x.supp j q hs, y.supp j q hs]

include hP in
theorem injective_pull_H (h : n ≤ m) (ha : a ≤ (n : ℤ) + b) :
    Function.Injective ((Cell.pull P (incl X h)).H a) :=
  Cx.Hom.injective_H_of _ (sub_add_cancel a 1) (surjective_pull_f P X h _)
    (injective_pull_f P X hP h ha)

include hP in
theorem bijective_pull_H (h : n ≤ m) (ha : a < (n : ℤ) + b) :
    Function.Bijective ((Cell.pull P (incl X h)).H a) :=
  ⟨injective_pull_H P X hP h ha.le,
   Cx.Hom.surjective_H_of _ rfl (surjective_pull_f P X h _)
    (injective_pull_f P X hP h (by omega))⟩

include hP in
theorem qisoLE_pull (h : n ≤ m) :
    (Cell.pull P (incl X h)).QisoLE ((n : ℤ) + b - 1) :=
  fun _ ha => bijective_pull_H P X hP h (by omega)

/-- Smallest nonnegative cutoff ensuring stabilization in degree a
from the uniform lower bound b. -/
def stableLevel (b a : ℤ) : ℕ := (a - b + 1).toNat

theorem stableLevel_le : stableLevel b a ≤ n ↔ a < (n : ℤ) + b := by
  unfold stableLevel
  omega

/-- The stable group computed at the canonical finite cutoff. Its comparison
with larger cutoffs uses the hypothesis that all levels vanish below b. -/
abbrev stableH (b a : ℤ) : AddCommGrpCat.{w} :=
  ((obj (stableLevel b a) X).coh P).H a

include hP in
/-- The comparison to the canonical cutoff is the actual restriction map. -/
def stableEquiv (ha : a < (n : ℤ) + b) : ((obj n X).coh P).H a ≃+ stableH P X b a :=
  AddEquiv.ofBijective ((Cell.pull P (incl X (stableLevel_le.mpr ha))).H a)
    (bijective_pull_H P X hP _ (stableLevel_le.mp le_rfl))

/-- The cohomology map induced by a simplicial map at a fixed finite cutoff. -/
def pullH (n : ℕ) (a : ℤ) {X Y : SimplicialObject C} (f : X ⟶ Y) :
    ((obj n Y).coh P).H a →+ ((obj n X).coh P).H a :=
  (Cell.pull P (map n f)).H a

@[simp] theorem pullH_id (n : ℕ) (a : ℤ) :
    pullH P n a (𝟙 X) = AddMonoidHom.id _ := by
  rw [pullH, map_id, Cell.pull_id, Cx.id_H]

theorem pullH_comp (n : ℕ) (a : ℤ) {X Y Z : SimplicialObject C}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullH P n a (f ≫ g) = (pullH P n a f).comp (pullH P n a g) := by
  rw [pullH, map_comp, Cell.pull_comp, Cx.comp_H]
  rfl

/-- Restriction and simplicial pullback commute on cohomology. -/
theorem pullH_natural (h : n ≤ m) {X Y : SimplicialObject C} (f : X ⟶ Y)
    (x : ((obj m Y).coh P).H a) :
    pullH P n a f ((Cell.pull P (incl Y h)).H a x) =
      (Cell.pull P (incl X h)).H a (pullH P m a f x) := by
  have e := congrArg (fun z => (Cell.pull P z).H a x) (incl_natural f h)
  simp only [Cell.pull_comp, Cx.comp_H, AddMonoidHom.comp_apply] at e
  exact e

/-- Pullback on the stable groups, computed at the canonical cutoff. -/
abbrev stablePull (b a : ℤ) {X Y : SimplicialObject C} (f : X ⟶ Y) :
    stableH P Y b a →+ stableH P X b a :=
  pullH P (stableLevel b a) a f

/-- The comparison with a larger truncation is natural for pullback. -/
theorem stableEquiv_natural {X Y : SimplicialObject C}
    (hX : ∀ j : ℕ, (P.obj (op (X _⦋j⦌))).IsGE b)
    (hY : ∀ j : ℕ, (P.obj (op (Y _⦋j⦌))).IsGE b)
    (ha : a < (n : ℤ) + b) (f : X ⟶ Y) (x : ((obj n Y).coh P).H a) :
    stablePull P b a f (stableEquiv P Y hY ha x) =
      stableEquiv P X hX ha (pullH P n a f x) :=
  pullH_natural P (stableLevel_le.mpr ha) f x

include hP in
/-- All restrictions to a stable truncation give the same comparison. -/
theorem stableEquiv_trans (h : n ≤ m) (ha : a < (n : ℤ) + b)
    (x : ((obj m X).coh P).H a) :
    stableEquiv P X hP ha ((Cell.pull P (incl X h)).H a x) =
      stableEquiv P X hP (show a < (m : ℤ) + b by omega) x := by
  have e := congrArg (fun z => (Cell.pull P z).H a x)
    (incl_trans X (stableLevel_le.mpr ha) h)
  simp only [Cell.pull_comp, Cx.comp_H, AddMonoidHom.comp_apply] at e
  exact e

/-- A contravariant group-valued functor at the canonical cutoff. Stability
holds whenever the presheaf is pointwise bounded below by b. -/
def stableFunctor (b a : ℤ) : (SimplicialObject C)ᵒᵖ ⥤ AddCommGrpCat.{w} where
  obj X := stableH P X.unop b a
  map f := ConcreteCategory.ofHom (C := AddCommGrpCat) (stablePull P b a f.unop)
  map_id X := AddCommGrpCat.hom_ext (pullH_id P X.unop (stableLevel b a) a)
  map_comp f g := AddCommGrpCat.hom_ext (pullH_comp P (stableLevel b a) a g.unop f.unop)

section Linear

variable (R : Type*) [Ring R] [Cx.ScalarF R P]

/-- Linear pullback for presheaves with scalar action. -/
def pullHLinear (n : ℕ) (a : ℤ) {X Y : SimplicialObject C} (f : X ⟶ Y) :
    ((obj n Y).coh P).H a →ₗ[R] ((obj n X).coh P).H a :=
  (Cell.pull P (map n f)).HLinear (Cell.pull_linear P R _) a

include hP in
/-- Restriction to the canonical cutoff is linear over presheaf scalars. -/
def stableLinearEquiv (ha : a < (n : ℤ) + b) :
    ((obj n X).coh P).H a ≃ₗ[R] stableH P X b a :=
  { stableEquiv P X hP ha with
    map_smul' := (Cell.pull_linear P R (incl X (stableLevel_le.mpr ha))).H_smul }

end Linear

end StackMHS.Descent.SimplicialCell
