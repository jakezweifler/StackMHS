module

public import StackMHS.Betti.Lefschetz.HSOps
public import StackMHS.Weights.SpectralObjectCellExact
import Mathlib.Algebra.Exact.Basic

/-!
# The exact sequence of a triple

For D → E → X and a chosen composite D → X the singular groups of
(X,E), (X,D) and (E,D) form a long exact sequence. The first two arrows
are the actual pullbacks on mapping fibers. The connecting map projects
to H(E) before taking the connecting map of (X,E). This choice of sign
agrees with the octahedral sequence of cells.

We work with any diagram of spaces and any coefficient ring.
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.Triple

open Weights.CellTower

variable {C : Type*} [Category* C] (F : C ⥤ TopCat.{0}) (R : Type) [Ring R]
    {D E X : C} (u : D ⟶ E) (v : E ⟶ X) (t : D ⟶ X) (e : u ≫ v = t)
    (i : ℤ) {j : ℤ} (h : i + 1 = j)

def left : relCohom R (F.map v).hom i →ₗ[R] relCohom R (F.map t).hom i :=
  relPullH R _ _ (F.map (𝟙 X)).hom (F.map u).hom
    (congrArg TopCat.Hom.hom (show F.map t ≫ F.map (𝟙 X) = F.map u ≫ F.map v by
      rw [F.map_id, Category.comp_id, ← F.map_comp, e])) i

def right : relCohom R (F.map t).hom i →ₗ[R] relCohom R (F.map u).hom i :=
  relPullH R _ _ (F.map v).hom (F.map (𝟙 D)).hom
    (congrArg TopCat.Hom.hom (show F.map u ≫ F.map v = F.map (𝟙 D) ≫ F.map t by
      rw [F.map_id, Category.id_comp, ← F.map_comp, e])) i

def delta : relCohom R (F.map u).hom i →ₗ[R] relCohom R (F.map v).hom j :=
  δH R (F.map v).hom h ∘ₗ πH R (F.map u).hom i

include e in
private theorem sq : singleMap u ≫ singleMap v = singleMap t := by
  rw [← singleMap_comp, e]

private abbrev a :=
  pullS F R i (leftArrow (singleMap u) (singleMap v) (singleMap t) (sq u v t e))

private abbrev b :=
  pullS F R i (rightArrow (singleMap u) (singleMap v) (singleMap t) (sq u v t e))

private abbrev c :=
  δS F R (singleMap v) h ∘ₗ pullS F R i (inCone (singleMap u))

private theorem left_comm :
    left F R u v t e i ∘ₗ (pairS F R i v).toLinearMap =
      (pairS F R i t).toLinearMap ∘ₗ a F R u v t e i := by
  apply LinearMap.ext
  intro x
  have H := pairS_pullS F R t v u (𝟙 X) (by rw [e, Category.comp_id]) x
  simp only [pairMap, singleMap_id] at H
  exact H.symm

private theorem right_comm :
    right F R u v t e i ∘ₗ (pairS F R i t).toLinearMap =
      (pairS F R i u).toLinearMap ∘ₗ b F R u v t e i := by
  apply LinearMap.ext
  intro x
  have H := pairS_pullS F R u t (𝟙 D) v (by rw [e, Category.id_comp]) x
  simp only [pairMap, singleMap_id] at H
  exact H.symm

private theorem delta_comm :
    delta F R u v i h ∘ₗ (pairS F R i u).toLinearMap =
      (pairS F R j v).toLinearMap ∘ₗ c F R u v i h := by
  apply LinearMap.ext
  intro x
  simp only [delta, c, LinearMap.comp_apply, LinearEquiv.coe_coe, πH_pairS, pairS_δS]

theorem exact_left_right :
    Function.Exact (left F R u v t e i) (right F R u v t e i) :=
  (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ _ _ _
    (left_comm F R u v t e i) (right_comm F R u v t e i)
    (pairS F R i v).surjective (pairS F R i t).bijective (pairS F R i u).injective).mp
    ((octahedral _ _ _ (sq u v t e) (via F R)).mid i)

theorem exact_right_delta :
    Function.Exact (right F R u v t e i) (delta F R u v i h) :=
  (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ _ _ _
    (right_comm F R u v t e i) (delta_comm F R u v i h)
    (pairS F R i t).surjective (pairS F R i u).bijective (pairS F R j v).injective).mp
    ((octahedral _ _ _ (sq u v t e) (via F R)).right h)

theorem exact_delta_left :
    Function.Exact (delta F R u v i h) (left F R u v t e j) :=
  (LinearMap.exact_iff_of_surjective_of_bijective_of_injective _ _ _ _ _ _ _
    (delta_comm F R u v i h) (left_comm F R u v t e j)
    (pairS F R i u).surjective (pairS F R j v).bijective (pairS F R j t).injective).mp
    ((octahedral _ _ _ (sq u v t e) (via F R)).left h)

end StackMHS.Betti.Triple
