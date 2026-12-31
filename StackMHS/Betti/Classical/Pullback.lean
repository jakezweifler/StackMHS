/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 0364b3e06d1c3b91010358658966a9ae79491f15.
Source lean/OAI/AlgebraicTopology/Cohomology/Singular/Formulas.lean.
Source lean/OAI/AlgebraicTopology/Cohomology/Singular/ContinuousFormulas.lean.
Selected the pullback formulas, generalized the universe and changed imports
and namespace for StackMHS on Lean 4.36.
-/
module

public import StackMHS.Betti.Classical.Functor
public import StackMHS.Betti.Classical.Evaluation

/-! # Evaluation of pullback on continuous singular simplices -/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace StackMHS.Singular

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : Type} [Ring R]

/-- A simplicial pullback evaluates on the image of the simplex. -/
theorem evaluation_pullback (M : ModuleCat.{u} R) {K L : SSet.{u}}
    (f : K ⟶ L) {n : ℕ} (s : K _⦋n⦌) :
    (simplicialPullback M f).f n ≫ simplicialEvaluation K M s =
      simplicialEvaluation L M (f.app _ s) := by
  change ((SSet.chainComplexMap f (op M)).f n).unop ≫
    simplicialEvaluation K M s = simplicialEvaluation L M (f.app _ s)
  simpa only [simplicialEvaluation, unop_comp] using
    congrArg Quiver.Hom.unop
      (SSet.ι_chainComplexMap_f (X := K) (Y := L) (R := op M) f s)

/-- The precomposition formula for an individual module-valued cochain. -/
theorem evaluation_pullback_apply (M : ModuleCat.{u} R) {K L : SSet.{u}}
    (f : K ⟶ L) {n : ℕ} (c : (simplicialCochains L M).X n) (s : K _⦋n⦌) :
    simplicialEvaluation K M s ((simplicialPullback M f).f n c) =
      simplicialEvaluation L M (f.app _ s) c := by
  simpa [ModuleCat.comp_apply] using
    ConcreteCategory.congr_hom (evaluation_pullback M f s) c

/-- In ordinary function coordinates, a simplicial pullback is precomposition. -/
theorem degreewiseFunctionIso_pullback (M : ModuleCat.{u} R) {K L : SSet.{u}}
    (f : K ⟶ L) {n : ℕ} (c : (simplicialCochains L M).X n) (s : K _⦋n⦌) :
    (degreewiseFunctionIso K M n).hom ((simplicialPullback M f).f n c) s =
      (degreewiseFunctionIso L M n).hom c (f.app _ s) := by
  calc
    _ = simplicialEvaluation K M s ((simplicialPullback M f).f n c) :=
      degreewiseFunctionIso_hom_apply K M _ s
    _ = simplicialEvaluation L M (f.app _ s) c := evaluation_pullback_apply M f c s
    _ = _ := (degreewiseFunctionIso_hom_apply L M c (f.app _ s)).symm

/-- A continuous map of spaces acts on singular simplices by postcomposition. -/
theorem singularSimplicesEquivContinuousMap_map {X Y : TopCat.{u}}
    (f : X ⟶ Y) {n : ℕ} (s : singularSimplices X n) :
    singularSimplicesEquivContinuousMap Y n ((TopCat.toSSet.map f).app _ s) =
      f.hom.comp (singularSimplicesEquivContinuousMap X n s) := rfl

/-- Postcomposition agrees with the singular simplicial map under the inverse identification. -/
theorem singularSimplicesEquivContinuousMap_symm_map {X Y : TopCat.{u}}
    (f : X ⟶ Y) {n : ℕ} (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    (TopCat.toSSet.map f).app _ ((singularSimplicesEquivContinuousMap X n).symm s) =
      (singularSimplicesEquivContinuousMap Y n).symm (f.hom.comp s) := by
  apply (singularSimplicesEquivContinuousMap Y n).injective
  rw [singularSimplicesEquivContinuousMap_map, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- In functions on genuine continuous singular simplices, cochain pullback is
precomposition with postcomposition of simplices by the continuous map of spaces. -/
theorem singularDegreewiseContinuousFunctionIso_pullback (M : ModuleCat.{u} R)
    {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} (c : (singularCochains M Y).X n)
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    (singularDegreewiseContinuousFunctionIso M X n).hom ((singularPullback M f).f n c) s =
      (singularDegreewiseContinuousFunctionIso M Y n).hom c (f.hom.comp s) := by
  calc
    _ = (degreewiseFunctionIso (TopCat.toSSet.obj X) M n).hom
        ((singularPullback M f).f n c) ((singularSimplicesEquivContinuousMap X n).symm s) :=
      singularDegreewiseContinuousFunctionIso_hom_apply M X _ s
    _ = (degreewiseFunctionIso (TopCat.toSSet.obj Y) M n).hom c
        ((TopCat.toSSet.map f).app _ ((singularSimplicesEquivContinuousMap X n).symm s)) :=
      degreewiseFunctionIso_pullback M (TopCat.toSSet.map f) c _
    _ = _ := by
      rw [singularSimplicesEquivContinuousMap_symm_map]
      exact (singularDegreewiseContinuousFunctionIso_hom_apply M Y c (f.hom.comp s)).symm

end StackMHS.Singular
