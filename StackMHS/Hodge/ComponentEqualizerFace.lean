module

public import StackMHS.Weights.ConvergenceCechPower

/-!
# Face squares of the Čech nerve

The first endpoint square is the kernel pair of the augmentation.
In all higher degrees the first face forms pullback squares with
each other face. These statements use the actual wide pullbacks in
the Čech nerve functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open StackMHS.Descent.CechBaseChange
open scoped Simplicial

namespace StackMHS.Weights.CechPower

variable {C : Type*} [Category* C] [HasFiniteLimits C] {A B : C} (p : A ⟶ B)

theorem zeroIso_base : (zeroIso p).hom ≫ p = base p (op ⦋0⦌) := proj_comp p _ _

theorem delta_zero (n : ℕ) : (nerve p).δ (0 : Fin (n + 2)) = tail p n := by
  apply hom_ext p _
  · exact (map_base p (SimplexCategory.δ (0 : Fin (n + 2))).op).trans (tail_base p n).symm
  · intro k
    have h : (nerve p).δ (0 : Fin (n + 2)) ≫ proj p (op ⦋n⦌) k =
        proj p (op ⦋n + 1⦌) ((SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom k) :=
      WidePullback.lift_π _ _ _ _ _
    rw [h, tail_proj]
    rfl

theorem delta_succ_proj {n : ℕ} (i : Fin (n + 1)) :
    (nerve p).δ i.succ ≫ proj p (op ⦋n⦌) 0 = proj p (op ⦋n + 1⦌) 0 := by
  have h : (nerve p).δ i.succ ≫ proj p (op ⦋n⦌) 0 =
      proj p (op ⦋n + 1⦌) ((SimplexCategory.δ i.succ).toOrderHom 0) :=
    WidePullback.lift_π _ _ _ _ _
  rw [h]
  exact congrArg (proj p (op ⦋n + 1⦌)) (Fin.succ_succAbove_zero i)

theorem face_square {n : ℕ} (i : Fin (n + 2)) :
    IsPullback ((nerve p).δ i.succ) ((nerve p).δ 0)
      ((nerve p).δ 0) ((nerve p).δ i) := by
  have hp := isPullback_succ p n
  rw [← delta_zero] at hp
  refine IsPullback.of_right ?_ ((nerve p).δ_comp_δ (Fin.zero_le i)) hp
  have e : (nerve p).δ i ≫ base p (op ⦋n⦌) = base p (op ⦋n + 1⦌) :=
    map_base p (SimplexCategory.δ i).op
  rw [delta_succ_proj, e, delta_zero]
  exact isPullback_succ p (n + 1)

theorem endpoint_square :
    IsPullback ((nerve p).δ (0 : Fin 2)) ((nerve p).δ 1)
      (base p (op ⦋0⦌)) (base p (op ⦋0⦌)) := by
  have hp : IsPullback (zeroIso p).hom (base p (op ⦋0⦌)) p (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [zeroIso_base, Category.comp_id]⟩
  have h (i : Fin 2) : (nerve p).δ i ≫ base p (op ⦋0⦌) = base p (op ⦋1⦌) :=
    map_base p (SimplexCategory.δ i).op
  have e : (nerve p).δ (1 : Fin 2) ≫ (zeroIso p).hom = proj p (op ⦋1⦌) 0 :=
    delta_succ_proj p (0 : Fin 1)
  apply IsPullback.flip
  refine IsPullback.of_right ?_ ((h 1).trans (h 0).symm) hp
  rw [e, Category.comp_id, delta_zero]
  exact isPullback_succ p 0

end StackMHS.Weights.CechPower
