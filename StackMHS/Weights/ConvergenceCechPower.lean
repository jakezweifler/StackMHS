module

public import StackMHS.Descent.CechBaseChange
public import StackMHS.Betti.Point.Limits
public import StackMHS.Geometry.Proj.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth and quasi-projective Čech powers

The Čech level with n+2 factors is the pullback of the level with n+1
factors and one more copy of the source. The projection to the shorter
tuple is thus a base change of the original morphism. In particular, if
a smooth map has smooth quasi-projective source over the ground field,
each level is smooth quasi-projective. The base need not be quasi-projective.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped Simplicial

universe u

namespace StackMHS.Weights.CechPower

open Descent.CechBaseChange

section General

variable {C : Type*} [Category* C] [HasFiniteLimits C] {A B : C} (p : A ⟶ B)

/-- A one-factor Čech power is the source. -/
def zeroIso : (nerve p) _⦋0⦌ ≅ A where
  hom := proj p _ 0
  inv := lift p _ p (fun _ => 𝟙 A) (fun _ => Category.id_comp _)
  hom_inv_id := by
    apply hom_ext p _
    · rw [Category.assoc, lift_base, proj_comp, Category.id_comp]
    · intro j
      obtain rfl : j = 0 := @Subsingleton.elim (Fin 1) _ _ _
      rw [Category.assoc, lift_proj, Category.comp_id, Category.id_comp]
  inv_hom_id := lift_proj ..

/-- Delete the first factor of a nontrivial power. -/
def tail (n : ℕ) : (nerve p) _⦋n + 1⦌ ⟶ (nerve p) _⦋n⦌ :=
  lift p _ (base p _) (fun k => proj p _ k.succ) (fun _ => proj_comp ..)

@[reassoc]
theorem tail_proj (n : ℕ) (k : Fin (n + 1)) :
    tail p n ≫ proj p (op ⦋n⦌) k = proj p (op ⦋n + 1⦌) k.succ :=
  lift_proj ..

@[reassoc]
theorem tail_base (n : ℕ) :
    tail p n ≫ base p (op ⦋n⦌) = base p (op ⦋n + 1⦌) :=
  lift_base ..

/-- Pullback description of the next power, independently of any choices
of iterated pullback objects. -/
theorem isPullback_succ (n : ℕ) :
    IsPullback (proj p (op ⦋n + 1⦌) 0) (tail p n) p (base p (op ⦋n⦌)) := by
  refine IsPullback.mk' ((proj_comp p _ _).trans (tail_base p n).symm) ?_ ?_
  · intro T a b h₀ h
    apply hom_ext p _
    · rw [← tail_base p n, ← Category.assoc, ← Category.assoc, h]
    · intro k
      cases k using Fin.cases with
      | zero => exact h₀
      | succ k => rw [← tail_proj p n k, ← Category.assoc, ← Category.assoc, h]
  · intro T x y h
    let t : Fin (n + 2) → (T ⟶ A) := Fin.cases x (fun k => y ≫ proj p (op ⦋n⦌) k)
    have ht (k : Fin (n + 2)) : t k ≫ p = y ≫ base p (op ⦋n⦌) := by
      cases k using Fin.cases with
      | zero => exact h
      | succ k =>
        change (y ≫ proj p (op ⦋n⦌) k) ≫ p = _
        rw [Category.assoc, proj_comp]
    refine ⟨lift p (op ⦋n + 1⦌) _ _ ht, lift_proj .., hom_ext p _ ?_ ?_⟩
    · rw [Category.assoc, tail_base, lift_base]
    · intro k
      rw [Category.assoc, tail_proj, lift_proj]
      rfl

end General

variable {S : Scheme.{u}} {A B : SFT S} (p : A ⟶ B)

/-- Closure under base change and composition suffices for induction on the powers. -/
theorem property (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]
    (hi : ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsIso f], P f)
    (hf : P p.hom) (ha : P A.π) (n : ℕ) :
    P ((nerve p) _⦋n⦌).π := by
  induction n with
  | zero =>
    rw [← (zeroIso p).hom.over]
    exact P.comp_mem _ _ (hi _) ha
  | succ n ih =>
    rw [← (tail p n).over]
    exact P.comp_mem _ _ (P.of_isPullback (SFT.isPullback_hom (isPullback_succ p n)) hf) ih

/-- Every Čech level is smooth if the map and its source are smooth. -/
theorem smooth [Smooth p.hom] [Smooth A.π] (n : ℕ) : Smooth ((nerve p) _⦋n⦌).π :=
  property p (@Smooth) (by intros; infer_instance) inferInstance inferInstance n

section QuasiProjective

variable {S₀ : Scheme.{0}} {B A : SFT S₀} (p : A ⟶ B)

/-- If the source is quasi-projective over S, so is every Čech level.
The target is separated over S by the definition of SFT. -/
theorem quasiProjective [IsQuasiProjective A.π] (n : ℕ) :
    IsQuasiProjective ((nerve p) _⦋n⦌).π := by
  have : IsQuasiProjective (p.hom ≫ B.π) := by rw [p.over]; infer_instance
  have : MorphismProperty.IsStableUnderComposition (@IsQuasiProjective) :=
    ⟨fun f g hf hg => IsQuasiProjective.comp f g⟩
  exact property p (@IsQuasiProjective) (by intros; infer_instance)
    (IsQuasiProjective.of_comp p.hom B.π)
    inferInstance n

/-- Projective source gives projective levels by the same pullback argument. -/
theorem projective [IsProjective A.π] (n : ℕ) :
    IsProjective ((nerve p) _⦋n⦌).π := by
  have : IsProjective (p.hom ≫ B.π) := by rw [p.over]; infer_instance
  have : MorphismProperty.IsStableUnderComposition (@IsProjective) :=
    ⟨fun f g hf hg => IsProjective.comp f g⟩
  exact property p (@IsProjective) (by intros; infer_instance)
    (IsProjective.of_comp p.hom B.π) inferInstance n

end QuasiProjective

end StackMHS.Weights.CechPower
