module

public import StackMHS.Descent.BisimplicialMap

/-!
# Descent for maps with unique lifts given the vertices

For a relative zero-coskeleton the diagonal into the Čech resolution is a
homotopy equivalence in every column. Thus descent along each level of
the map implies an isomorphism on simplicial cohomology. The comparison
itself is the ordinary pullback.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe v u

namespace StackMHS.Descent.RelativeCech

open SimplicialBetti RelativeVertices

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)
    {X Y : SimplicialObject C} (f : X ⟶ Y)

/-- The diagonal into any Čech power induces an isomorphism on singular
cohomology, with inverse given by any projection. -/
theorem bijective_diag (hf : Lifts f) (i : SimplexCategoryᵒᵖ) :
    Function.Bijective (pullS F R a (diag f i)) := by
  obtain ⟨H⟩ := projection_diag_homotopic f i hf 0
  have hl := pullS_homotopy F R a H
  rw [pullS_comp, pullS_id] at hl
  have hr := congrArg (pullS F R a) (diag_projection f i 0)
  rw [pullS_comp, pullS_id] at hr
  exact Function.bijective_iff_has_inverse.mpr ⟨pullS F R a (projection f i 0),
    fun x => DFunLike.congr_fun hl x, fun x => DFunLike.congr_fun hr x⟩

/-- The diagonal induces an isomorphism on stable total cohomology. -/
theorem bijective_diagonal (hf : Lifts f) :
    Function.Bijective (Bisimplicial.pullS F R a (Functor.whiskerRight (diagonal f) drop)) :=
  Bisimplicial.bijective_pullS_of_columns F R a _ fun j q =>
    bijective_diag F R q f hf (op ⦋j⦌)

/-- Descent on each level of a relative zero-coskeleton implies that the
original simplicial pullback is an isomorphism. -/
theorem bijective_of_comparison (hf : Lifts f)
    (h : ∀ i : ℕ, ∀ q : ℤ, Function.Bijective
      (comparisonS F R q (Arrow.mk (f.app (op ⦋i⦌))).augmentedCechNerve)) :
    Function.Bijective (pullS F R a f) := by
  let A := X ⋙ SimplicialObject.Augmented.const
  have hA : Function.Bijective (Bisimplicial.comparisonS F R a A) :=
    Bisimplicial.bijective_comparisonS F R a A fun i q =>
      (splitEquivS F R q _ (SimplicialObject.Augmented.ExtraDegeneracy.const (X _⦋i⦌))).bijective
  have hB := Bisimplicial.bijective_comparisonS F R a (rows f) h
  have hD := bijective_diagonal F R a f hf
  apply (hA.of_comp_iff' (pullS F R a f)).mp
  rw [← show (Bisimplicial.pullS F R a (Functor.whiskerRight (diagonal f) drop)) ∘
        (Bisimplicial.comparisonS F R a (rows f)) =
      (Bisimplicial.comparisonS F R a A) ∘ (pullS F R a f) from
      funext (Bisimplicial.comparisonS_natural F R a (diagonal f))]
  exact hD.comp hB

end StackMHS.Descent.RelativeCech
