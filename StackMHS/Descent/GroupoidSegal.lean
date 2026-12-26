module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Segal pullbacks from a nerve description on test objects

When simplices over each test object are identified with strings of
composable arrows, the operation of adjoining an edge to the left of
a string identifies the next level with a fiber product. We use this
criterion to control all schemes in the Stacks groupoid nerve starting
with the objects and arrows alone.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u v u' v'
namespace StackMHS.Descent.Groupoid.Segal

/-- Select the first edge of a nonempty string of arrows. -/
def edge (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.intervalEdge 0 1 (by omega)

/-- Drop the first vertex. -/
def tail (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.mpr h⟩

/-- Select the initial vertex. -/
def start (n : ℕ) : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ 0

/-- Select the final vertex of an edge. -/
def last : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.const _ _ 1

theorem edge_tail (n : ℕ) : last ≫ edge n = start n ≫ tail n := by
  ext i
  rfl

variable {D : Type u'} [Category.{v'} D] {n : ℕ}

/-- Restrict a string along a simplex operator. -/
abbrev restrict {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (a : ComposableArrows D n) :
    ComposableArrows D m :=
  a.whiskerLeft f.toOrderHom.monotone.functor

theorem strings_ext {a b : ComposableArrows D (n+1)}
    (h : restrict (edge n) a = restrict (edge n) b)
    (t : restrict (tail n) a = restrict (tail n) b) : a = b :=
  ComposableArrows.ext_succ (Functor.congr_obj h 0) t
    (Functor.congr_hom h (homOfLE (show (0 : Fin 2) ≤ 1 by decide)))

theorem strings_lift (a : ComposableArrows D 1) (b : ComposableArrows D n)
    (h : restrict last a = restrict (start n) b) :
    ∃ c : ComposableArrows D (n+1), restrict (edge n) c = a ∧ restrict (tail n) c = b := by
  have he : a.right = b.left := Functor.congr_obj h 0
  let c := b.precomp (a.hom ≫ eqToHom he)
  refine ⟨c, ComposableArrows.ext₁ rfl he.symm ?_, ComposableArrows.precomp_δ₀ ..⟩
  exact (Category.id_comp (a.hom ≫ eqToHom he)).symm

variable {C : Type u} [Category.{v} C] (X : SimplicialObject C)

/-- The Segal square obtained by cutting a string after its first edge.
No category on test objects is required to have limits. -/
theorem isPullback (D : C → Type u') [∀ T, Category.{v'} (D T)]
    (e : ∀ n T, (T ⟶ X _⦋n⦌) ≃ ComposableArrows (D T) n)
    (he : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (T : C) (x : T ⟶ X _⦋n⦌),
      e m T (x ≫ X.map f.op) = restrict f (e n T x))
    (n : ℕ) :
    IsPullback (X.map (edge n).op) (X.map (tail n).op) (X.map last.op) (X.map (start n).op) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, edge_tail]
  · intro T a b h₁ h₂
    apply (e (n+1) T).injective
    apply strings_ext
    · rw [← he, ← he, h₁]
    · rw [← he, ← he, h₂]
  · intro T a b h
    obtain ⟨c, h₁, h₂⟩ := strings_lift (e 1 T a) (e n T b) (by rw [← he, ← he, h])
    refine ⟨(e (n+1) T).symm c, (e 1 T).injective ?_, (e n T).injective ?_⟩
    · rw [he, Equiv.apply_symm_apply, h₁]
    · rw [he, Equiv.apply_symm_apply, h₂]

end StackMHS.Descent.Groupoid.Segal
