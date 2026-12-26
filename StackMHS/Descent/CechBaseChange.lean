module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# Base change for Čech nerves

In a category with finite limits, the map of augmented Čech nerves induced
by a pullback square is again a pullback over the base in every degree.
This allows the choice of representatives for the iterated fiber products
to vary independently.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe u v
namespace StackMHS.Descent.CechBaseChange

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {A B S T W : C} (p : A ⟶ S) (i : SimplexCategoryᵒᵖ)

/-- The ordinary Čech nerve using the chosen wide pullbacks in C. -/
abbrev nerve := (Arrow.mk p).cechNerve

/-- The map from a Čech power to the base. -/
abbrev base : (nerve p).obj i ⟶ S :=
  WidePullback.base (objs := fun _ : Fin (i.unop.len + 1) => A) (fun _ => p)

/-- The projection from a Čech power to one of its factors. -/
abbrev proj (k : Fin (i.unop.len+1)) : (nerve p).obj i ⟶ A :=
  WidePullback.π (objs := fun _ : Fin (i.unop.len + 1) => A) (fun _ => p) k

@[reassoc] theorem proj_comp (k : Fin (i.unop.len+1)) : proj p i k ≫ p = base p i :=
  WidePullback.π_arrow _ _

@[reassoc] theorem map_base {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    (nerve p).map f ≫ base p j = base p i :=
  WidePullback.lift_base _ _ _ _

theorem hom_ext {u v : T ⟶ (nerve p).obj i}
    (hb : u ≫ base p i = v ≫ base p i)
    (h : ∀ k, u ≫ proj p i k = v ≫ proj p i k) : u = v :=
  WidePullback.hom_ext (objs := fun _ : Fin (i.unop.len+1) => A) (fun _ => p) u v h hb

/-- Lift compatible coordinates to a Čech power. -/
def lift (a : T ⟶ S) (b : Fin (i.unop.len+1) → (T ⟶ A)) (e : ∀ k, b k ≫ p = a) :
    T ⟶ (nerve p).obj i :=
  WidePullback.lift (objs := fun _ : Fin (i.unop.len+1) => A) (arrows := fun _ => p) a b e

@[reassoc] theorem lift_base (a : T ⟶ S) (b e) : lift p i a b e ≫ base p i = a :=
  WidePullback.lift_base _ _ _ _

@[reassoc] theorem lift_proj (a : T ⟶ S) (b e k) : lift p i a b e ≫ proj p i k = b k :=
  WidePullback.lift_π _ _ _ _ _

variable {p} {q : B ⟶ S} {r : W ⟶ A} {s : W ⟶ B} (h : IsPullback r s p q)

/-- Map on Čech powers induced by a Cartesian square. -/
def changeBase : nerve r ⟶ nerve q :=
  Arrow.mapCechNerve (Arrow.homMk s p h.w.symm : Arrow.mk r ⟶ Arrow.mk q)

@[reassoc] theorem changeBase_base :
    (changeBase h).app i ≫ base q i = base r i ≫ p :=
  WidePullback.lift_base _ _ _ _

@[reassoc] theorem changeBase_proj (k : Fin (i.unop.len+1)) :
    (changeBase h).app i ≫ proj q i k = proj r i k ≫ s :=
  WidePullback.lift_π _ _ _ _ _

/-- Finite Čech powers commute with pullback, in any category with finite limits. -/
theorem isPullback : IsPullback (base r i) ((changeBase h).app i) p (base q i) := by
  refine IsPullback.mk' (changeBase_base i h).symm ?_ ?_
  · intro T a b h₁ h₂
    apply hom_ext r i h₁
    intro k
    apply h.hom_ext
    · rw [Category.assoc, Category.assoc, proj_comp]
      exact h₁
    · rw [Category.assoc, Category.assoc, ← changeBase_proj i h, ← Category.assoc,
        ← Category.assoc, h₂]
  · intro T a b e
    have hk (k) : a ≫ p = (b ≫ proj q i k) ≫ q := by rw [Category.assoc, proj_comp, e]
    let l := lift r i a (fun k => h.lift a (b ≫ proj q i k) (hk k))
      (fun _ => h.lift_fst _ _ _)
    refine ⟨l, lift_base .., hom_ext q i ?_ ?_⟩
    · rw [Category.assoc, changeBase_base, ← Category.assoc, lift_base, e]
    · intro k
      rw [Category.assoc, changeBase_proj, ← Category.assoc, lift_proj, IsPullback.lift_snd]

end StackMHS.Descent.CechBaseChange
