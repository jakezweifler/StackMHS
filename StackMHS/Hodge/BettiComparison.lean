/-
Includes the argument of Cell.barB_castB from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Deligne/Mixed.lean.
Generalize from fields to any pointed base and extend to complexified cohomology.
-/
module

public import StackMHS.Betti.Finiteness
public import StackMHS.Betti.Lefschetz.CoeffB
public import StackMHS.Hodge.Morphism

/-!
# Complexification of Betti cohomology

For a finite formal complex of separated finite type schemes, compare the
complexification of rational Betti cohomology with complex Betti cohomology.
The comparison respects conjugation, pullback and the connecting map. This
lets us use opposition on complex cochains to construct a rational MHS once
the rationality of the geometric weights has been established.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped TensorProduct ComplexConjugate

namespace StackMHS.Betti

variable {S T : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ)

/-- The coefficient comparison, with no assumptions on the regularity of the fiber. -/
def complexifyHB : ℂ ⊗[ℚ] X.HB s ℚ i ≃ₗ[ℂ] X.HB s ℂ i :=
  (isBaseChange_HB X s i).equiv

@[simp] theorem complexifyHB_tmul (z : ℂ) (x : X.HB s ℚ i) :
    complexifyHB X s i (z ⊗ₜ[ℚ] x) = z • X.castB s i ℚ ℂ x :=
  IsBaseChange.equiv_tmul _ _ _

theorem complexifyHB_conj (x : ℂ ⊗[ℚ] X.HB s ℚ i) :
    complexifyHB X s i (conjC _ x) =
      X.coeffB s i (starRingEnd ℂ) (complexifyHB X s i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z y =>
    rw [conjC_tmul, complexifyHB_tmul, complexifyHB_tmul, map_smulₛₗ,
      ← Cell.coeffB_algebraMap, ← Cell.coeffB_comp,
      Subsingleton.elim ((starRingEnd ℂ).comp (algebraMap ℚ ℂ)) (algebraMap ℚ ℂ)]
  | add _ _ hx hy => simp only [map_add, hx, hy]

theorem complexifyHB_subspace (P : Submodule ℚ (X.HB s ℚ i)) :
    (P.baseChange ℂ).map (complexifyHB X s i).toLinearMap =
      Submodule.span ℂ (X.castB s i ℚ ℂ '' P) := by
  rw [Submodule.baseChange_eq_span, Submodule.map_span, Submodule.map_coe, Set.image_image]
  simp only [LinearEquiv.coe_coe, TensorProduct.mk_apply, complexifyHB_tmul, one_smul]

variable {X} {Y : Cell (SFT S)}

theorem complexifyHB_pullB (f : X ⟶ Y) (x : ℂ ⊗[ℚ] Y.HB s ℚ i) :
    complexifyHB X s i ((Cell.pullB s ℚ i f).baseChange ℂ x) =
      Cell.pullB s ℂ i f (complexifyHB Y s i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z y =>
    simp only [LinearMap.baseChange_tmul, complexifyHB_tmul, map_smul]
    exact congrArg (z • ·) (Cell.coeffB_pullB s i f (algebraMap ℚ ℂ) y)
  | add _ _ hx hy => simp only [map_add, hx, hy]

theorem complexifyHB_δB (f : X ⟶ Y) {j : ℤ} (h : i + 1 = j) (x : ℂ ⊗[ℚ] X.HB s ℚ i) :
    complexifyHB (Cell.cone f) s j ((Cell.δB s ℚ f h).baseChange ℂ x) =
      Cell.δB s ℂ f h (complexifyHB X s i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z y =>
    simp only [LinearMap.baseChange_tmul, complexifyHB_tmul, map_smul]
    exact congrArg (z • ·)
      (Cell.δS_postS (SFT.anFunctor s) ℚ f (algebraMap ℚ ℂ).toAddMonoidHom h y).symm
  | add _ _ hx hy => simp only [map_add, hx, hy]

variable {s i}

theorem complexifyHB_along {Y : Cell (SFT T)} {t : T.pt ℂ} {u : S ⟶ T}
    (h : u.pt s = t) (f : Cell.Along X Y u) (x : ℂ ⊗[ℚ] Y.HB t ℚ i) :
    complexifyHB X s i ((f.pullB ℚ i h).baseChange ℂ x) =
      f.pullB ℂ i h (complexifyHB Y t i x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z y =>
    simp only [LinearMap.baseChange_tmul, complexifyHB_tmul, map_smul]
    exact congrArg (z • ·) (Cell.Along.coeffB_pullB i h f (algebraMap ℚ ℂ) y)
  | add _ _ hx hy => simp only [map_add, hx, hy]

open OAI.NumberTheory.Transcendence.Groups

/-- Transport opposition on complex Betti cohomology back to the canonical
complexification. The weight subspaces have to come from the rational ones. -/
def ofOpposedHB (X : Cell (SFT S)) (s : S.pt ℂ) (i : ℤ)
    (W : ℤ → Submodule ℚ (X.HB s ℚ i)) (F : ℤ → Submodule ℂ (X.HB s ℂ i))
    (opp : IsOpposed (fun w => Submodule.span ℂ (X.castB s i ℚ ℂ '' W w)) F
      (fun p => (F p).comap (X.coeffB s i (starRingEnd ℂ)))) : MHS (X.HB s ℚ i) where
  W := W
  F p := (F p).comap (complexifyHB X s i).toLinearMap
  opposed := by
    let E := Submodule.orderIsoMapComap (complexifyHB X s i)
    have hw (w : ℤ) :
        E.symm (Submodule.span ℂ (X.castB s i ℚ ℂ '' W w)) = (W w).baseChange ℂ := by
      rw [← complexifyHB_subspace]
      exact E.symm_apply_apply _
    have hg (p : ℤ) :
        E.symm ((F p).comap (X.coeffB s i (starRingEnd ℂ))) =
          conjSub ((F p).comap (complexifyHB X s i).toLinearMap) := by
      ext x
      change X.coeffB s i (starRingEnd ℂ) (complexifyHB X s i x) ∈ F p ↔
        complexifyHB X s i (conjC _ x) ∈ F p
      rw [complexifyHB_conj]
    have hf (p : ℤ) : E.symm (F p) = (F p).comap (complexifyHB X s i).toLinearMap := rfl
    simpa only [hw, hg, hf] using opp.orderIso E.symm

end StackMHS.Betti
