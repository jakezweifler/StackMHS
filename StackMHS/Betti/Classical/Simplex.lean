/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Simplex.lean,
Git blob 45b5ea75dac82f0e4a2796023e2db2193b366c20.
-/
module

public import StackMHS.Betti.Classical.Evaluation
public import StackMHS.Betti.Singular.Scalar

/-!
# Matching the two models of an oriented simplex

Mathlib stores a finitely supported weight function. The Betti port stores
an ordinary function on a finite index set. The change of coordinates also
commutes with inserting a vertex of weight zero.
-/

@[expose] public noncomputable section

open Convexity OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Singular

/-- Forget finite support, retaining every barycentric coordinate. -/
def simplexHomeo (n : ℕ) : StdSimplex ℝ (Fin (n+1)) ≃ₜ simplex n where
  toFun w := ⟨w.weights, w.weights_nonneg, w.total_of_fintype⟩
  invFun w :=
    { weights := Finsupp.equivFunOnFinite.symm w.val
      nonneg i := by simpa using w.property.1 i
      total := by simpa [Finsupp.sum_fintype] using w.property.2 }
  left_inv w := by ext; simp
  right_inv w := by apply Subtype.ext; ext; simp
  continuous_toFun := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous.subtype_mk _
  continuous_invFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
    convert (continuous_subtypeVal (p := fun w => w ∈ barycentricSimplex (Fin (n+1)))) using 1
    ext
    simp

theorem simplexHomeo_face {n : ℕ} (i : Fin (n+2)) (x : StdSimplex ℝ (Fin (n+1))) :
    simplexHomeo (n+1) (standardSimplexFace i x) = face i (simplexHomeo n x) := by
  apply Subtype.ext
  funext j
  change (x.weights.mapDomain i.succAbove) j =
    (FunOnFinite.linearMap ℝ ℝ i.succAbove (fun k => x.weights k)) j
  rw [Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp),
    FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  simp only [Finsupp.single_apply]

universe u

variable {X : TopCat.{u}} {Y : Type} [TopologicalSpace Y] (h : X ≃ₜ Y)

/-- Evaluation of a classical simplicial cochain in the coordinates used
in the singular cochains of the Betti construction. -/
def bettiEval (n : ℕ) :
    (singularCochains (ModuleCat.of ℚ (ULift.{u} ℚ)) X).X n ≃+
      (cochain ℚ Y).E (n:ℤ) :=
  (singularDegreewiseContinuousFunctionIso (ModuleCat.of ℚ (ULift.{u} ℚ)) X n).toLinearEquiv.toAddEquiv.trans
    ((AddEquiv.arrowCongr ((simplexHomeo n).continuousMapCongr h) AddEquiv.ulift).trans
      (Betti.eval n rfl).symm)

theorem bettiEval_d (n : ℕ) (c : (singularCochains (ModuleCat.of ℚ (ULift.{u} ℚ)) X).X n) :
    bettiEval h (n+1) ((singularCochains (ModuleCat.of ℚ (ULift.{u} ℚ)) X).d n (n+1) c) =
    (cochain ℚ Y).d (show (n:ℤ)+1 = ↑(n+1) from (Nat.cast_succ n).symm) (bettiEval h n c) := by
  apply Betti.eval_ext (n+1) rfl
  intro s
  rw [Betti.eval_d rfl]
  let M := ModuleCat.of ℚ (ULift.{u} ℚ)
  let σ (m : ℕ) (t : C(simplex m, Y)) := ((simplexHomeo m).continuousMapCongr h).symm t
  change (AddEquiv.ulift : ULift.{u} ℚ ≃+ ℚ)
      ((singularDegreewiseContinuousFunctionIso M X (n+1)).hom
        ((singularCochains M X).d n (n+1) c) (σ (n+1) s)) = _
  rw [singularDegreewiseContinuousFunctionIso_coboundary, map_sum]
  unfold altSum
  apply Finset.sum_congr rfl
  intro i _
  have eq : (σ (n+1) s).comp (standardSimplexFace i) = σ n (s.comp (face i)) := by
    ext x
    exact congrArg (fun y => h.symm (s y)) (simplexHomeo_face i x)
  rw [map_zsmul, eq]
  rfl

end StackMHS.Singular
