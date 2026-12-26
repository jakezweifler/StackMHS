module

public import StackMHS.Descent.GroupoidNerve
public import StackMHS.Betti.Point.Limits
public import StackMHS.Geometry.Proj.Projective
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Geometry of the scheme groupoid nerve

Each new level is a pullback of the source along the initial vertex of
the remaining string. This propagates smoothness of the source and the
object scheme to all levels. Projectivity or quasi-projectivity of both
objects and arrows also suffices levelwise.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Stacks.Groupoids
open scoped Simplicial

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

theorem last_eq_source :
    (nerve G).map Segal.last.op =
      (arrowsIso G).hom ≫ source G ≫ (objectsIso G).inv := by
  have e : Segal.last = SimplexCategory.δ (0 : Fin 2) := by
    ext a
    obtain rfl : a = 0 := @Subsingleton.elim (Fin 1) _ _ _
    rfl
  rw [e, ← Category.assoc, ← delta_source, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

theorem level_property (P : MorphismProperty Scheme.{0})
    [P.IsStableUnderComposition] [P.IsStableUnderBaseChange]
    (hi : ∀ {V W : Scheme.{0}} (f : V ⟶ W) [IsIso f], P f)
    (hs : P (source G).hom) (h₀ : P (objects G).π) (n : ℕ) :
    P ((nerve G) _⦋n⦌).π := by
  induction n with
  | zero =>
    rw [← (objectsIso G).hom.over]
    exact P.comp_mem _ _ (hi _) h₀
  | succ n ih =>
    have h : P ((nerve G).map Segal.last.op).hom := by
      rw [last_eq_source, SFT.comp_hom, SFT.comp_hom]
      exact P.comp_mem _ _ (hi _) (P.comp_mem _ _ hs (hi _))
    rw [← ((nerve G).map (Segal.tail n).op).over]
    exact P.comp_mem _ _ (P.of_isPullback (SFT.isPullback_hom (segal G n)) h) ih

theorem level_smooth [Smooth (objects G).π] [Smooth (source G).hom] (n : ℕ) :
    Smooth ((nerve G) _⦋n⦌).π :=
  level_property G (@Smooth) (by intros; infer_instance) inferInstance inferInstance n

theorem level_quasiProjective [IsQuasiProjective (objects G).π]
    [IsQuasiProjective (arrows G).π] (n : ℕ) :
    IsQuasiProjective ((nerve G) _⦋n⦌).π := by
  have : IsQuasiProjective ((source G).hom ≫ (objects G).π) := by
    rw [(source G).over]
    infer_instance
  have : MorphismProperty.IsStableUnderComposition (@IsQuasiProjective) :=
    ⟨fun f g _ _ => IsQuasiProjective.comp f g⟩
  exact level_property G (@IsQuasiProjective) (by intros; infer_instance)
    (IsQuasiProjective.of_comp _ (objects G).π) inferInstance n

theorem level_projective [IsProjective (objects G).π] [IsProjective (arrows G).π] (n : ℕ) :
    IsProjective ((nerve G) _⦋n⦌).π := by
  have : IsProjective ((source G).hom ≫ (objects G).π) := by
    rw [(source G).over]
    infer_instance
  have : MorphismProperty.IsStableUnderComposition (@IsProjective) :=
    ⟨fun f g _ _ => IsProjective.comp f g⟩
  exact level_property G (@IsProjective) (by intros; infer_instance)
    (IsProjective.of_comp _ (objects G).π) inferInstance n

end StackMHS.Descent.Groupoid
