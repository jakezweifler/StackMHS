/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 0364b3e06d1c3b91010358658966a9ae79491f15.
Source lean/OAI/AlgebraicTopology/Cohomology/Singular/Coefficients.lean.
Source lean/OAI/AlgebraicTopology/Cohomology/Singular/Formulas.lean.
Source lean/OAI/AlgebraicTopology/Cohomology/Singular/ContinuousFormulas.lean.
Selected the evaluation and differential results.
Ported to Lean 4.36, changed namespace and generalized the universe.
Earlier version in jakezweifler/moduli-of-curves, Moduli/Nonvanishing/Betti/Evaluation.lean
(local draft, Git blob 32e320a7b70fed691d14fbf6fed49aec53a590d8).
-/
module

public import StackMHS.Betti.Classical.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-! # The singular coboundary on continuous simplices -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace StackMHS.Singular

universe u
variable {R : Type} [Ring R]

/-- Evaluate a simplicial cochain at a simplex. -/
def simplicialEvaluation (K : SSet.{u}) (M : ModuleCat.{u} R) {n : ℕ}
    (s : K _⦋n⦌) : (simplicialCochains K M).X n ⟶ M :=
  (K.ιChainComplex (R := op M) s).unop

/-- Cochains in degree `n` are all module-valued functions on the `n`-simplices. -/
def degreewiseFunctionIso (K : SSet.{u}) (M : ModuleCat.{u} R) (n : ℕ) :
    (simplicialCochains K M).X n ≅ ModuleCat.of R (K _⦋n⦌ → M) :=
  (opProductIsoCoproduct (fun _ : K _⦋n⦌ => M)).unop ≪≫
    ModuleCat.piIsoPi (fun _ : K _⦋n⦌ => M)

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The degreewise isomorphism respects evaluation at each simplex. -/
theorem degreewiseFunctionIso_evaluation (K : SSet.{u}) (M : ModuleCat.{u} R)
    {n : ℕ} (s : K _⦋n⦌) :
    (degreewiseFunctionIso K M n).hom ≫ ModuleCat.ofHom (LinearMap.proj s) =
      simplicialEvaluation K M s := by
  simp only [degreewiseFunctionIso, Iso.trans_hom, Iso.unop_hom, Category.assoc,
    ModuleCat.piIsoPi_hom_ker_subtype]
  simpa only [simplicialEvaluation, SSet.ιChainComplex, unop_comp,
    Quiver.Hom.unop_op] using
    congrArg Quiver.Hom.unop (π_comp_opProductIsoCoproduct_hom
      (fun _ : K _⦋n⦌ => M) s)

/-- Function coordinates of a cochain, evaluated at a simplex. -/
@[simp]
theorem degreewiseFunctionIso_hom_apply (K : SSet.{u}) (M : ModuleCat.{u} R)
    {n : ℕ} (c : (simplicialCochains K M).X n) (s : K _⦋n⦌) :
    (degreewiseFunctionIso K M n).hom c s = simplicialEvaluation K M s c := by
  exact ConcreteCategory.congr_hom (degreewiseFunctionIso_evaluation K M s) c

/-- The singular cochain object is the module of all functions on singular simplices. -/
def singularDegreewiseFunctionIso (M : ModuleCat.{u} R) (X : TopCat.{u}) (n : ℕ) :
    (singularCochains M X).X n ≅ ModuleCat.of R (singularSimplices X n → M) :=
  degreewiseFunctionIso (TopCat.toSSet.obj X) M n

/-- A genuine singular simplex is a continuous map from the standard simplex. -/
def singularSimplicesEquivContinuousMap (X : TopCat.{u}) (n : ℕ) :
    singularSimplices X n ≃ C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) :=
  TopCat.toSSetObjEquiv X (op ⦋n⦌)

/-- The degree-`n` singular cochain object is the module of all functions on the
continuous maps from the standard topological `n`-simplex. -/
def singularDegreewiseContinuousFunctionIso (M : ModuleCat.{u} R)
    (X : TopCat.{u}) (n : ℕ) :
    (singularCochains M X).X n ≅
      ModuleCat.of R (C(Convexity.StdSimplex ℝ (Fin (n + 1)), X) → M) :=
  singularDegreewiseFunctionIso M X n ≪≫
    (LinearEquiv.piCongrLeft' R (fun _ : singularSimplices X n => M)
      (singularSimplicesEquivContinuousMap X n)).toModuleIso

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Evaluating the cochain differential is the alternating sum of face evaluations. -/
theorem evaluation_coboundary (K : SSet.{u}) (M : ModuleCat.{u} R)
    {n : ℕ} (s : K _⦋n + 1⦌) :
    (simplicialCochains K M).d n (n + 1) ≫ simplicialEvaluation K M s =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • simplicialEvaluation K M (K.δ i s) := by
  simpa only [simplicialEvaluation, simplicialCochains, oppositeSimplicialChains,
    HomologicalComplex.unop_d, unop_comp, unop_sum, unop_zsmul] using
    congrArg Quiver.Hom.unop (K.ιChainComplex_d (R := op M) s)

/-- The alternating face formula for an individual module-valued cochain. -/
theorem evaluation_coboundary_apply (K : SSet.{u}) (M : ModuleCat.{u} R)
    {n : ℕ} (c : (simplicialCochains K M).X n) (s : K _⦋n + 1⦌) :
    simplicialEvaluation K M s ((simplicialCochains K M).d n (n + 1) c) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • simplicialEvaluation K M (K.δ i s) c := by
  simpa [ModuleCat.comp_apply] using
    ConcreteCategory.congr_hom (evaluation_coboundary K M s) c

/-- In ordinary function coordinates, the differential is the alternating face sum. -/
theorem degreewiseFunctionIso_coboundary (K : SSet.{u}) (M : ModuleCat.{u} R)
    {n : ℕ} (c : (simplicialCochains K M).X n) (s : K _⦋n + 1⦌) :
    (degreewiseFunctionIso K M (n + 1)).hom
        ((simplicialCochains K M).d n (n + 1) c) s =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        (degreewiseFunctionIso K M n).hom c (K.δ i s) := by
  calc
    _ = simplicialEvaluation K M s ((simplicialCochains K M).d n (n + 1) c) :=
      degreewiseFunctionIso_hom_apply K M _ s
    _ = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        simplicialEvaluation K M (K.δ i s) c := evaluation_coboundary_apply K M c s
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg (fun v : M => ((-1 : ℤ) ^ i.val) • v)
        (degreewiseFunctionIso_hom_apply K M c (K.δ i s)).symm

/-- The standard simplex face that omits barycentric coordinate `i`. -/
def standardSimplexFace {n : ℕ} (i : Fin (n + 2)) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), Convexity.StdSimplex ℝ (Fin (n + 2))) :=
  ⟨Convexity.StdSimplex.map i.succAbove, Convexity.StdSimplex.continuous_map ℝ i.succAbove⟩

/-- The face map is the actual map of topological standard simplices. -/
theorem standardSimplexFace_apply {n : ℕ} (i : Fin (n + 2))
    (z : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    standardSimplexFace i z = Convexity.StdSimplex.map i.succAbove z := rfl

/-- A face in the singular simplicial set is precomposition with its face inclusion. -/
theorem singularSimplicesEquivContinuousMap_face (X : TopCat.{u}) {n : ℕ}
    (s : singularSimplices X (n + 1)) (i : Fin (n + 2)) :
    singularSimplicesEquivContinuousMap X n ((TopCat.toSSet.obj X).δ i s) =
      (singularSimplicesEquivContinuousMap X (n + 1) s).comp (standardSimplexFace i) := by
  ext z
  exact TopCat.toSSetObjEquiv_δ_apply s i z

/-- The continuous-map-to-simplex identification also respects each face inclusion. -/
theorem singularSimplicesEquivContinuousMap_symm_face (X : TopCat.{u}) {n : ℕ}
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 2)), X)) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj X).δ i ((singularSimplicesEquivContinuousMap X (n + 1)).symm s) =
      (singularSimplicesEquivContinuousMap X n).symm (s.comp (standardSimplexFace i)) := by
  apply (singularSimplicesEquivContinuousMap X n).injective
  rw [singularSimplicesEquivContinuousMap_face, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The continuous-simplex function isomorphism evaluates through the inverse simplex equivalence. -/
theorem singularDegreewiseContinuousFunctionIso_hom_apply (M : ModuleCat.{u} R)
    (X : TopCat.{u}) {n : ℕ} (c : (singularCochains M X).X n)
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    (singularDegreewiseContinuousFunctionIso M X n).hom c s =
      (degreewiseFunctionIso (TopCat.toSSet.obj X) M n).hom c
        ((singularSimplicesEquivContinuousMap X n).symm s) := rfl

/-- In functions on genuine continuous singular simplices, the differential is the usual
alternating sum of restrictions to the topological simplex faces. -/
theorem singularDegreewiseContinuousFunctionIso_coboundary (M : ModuleCat.{u} R)
    (X : TopCat.{u}) {n : ℕ} (c : (singularCochains M X).X n)
    (s : C(Convexity.StdSimplex ℝ (Fin (n + 2)), X)) :
    (singularDegreewiseContinuousFunctionIso M X (n + 1)).hom
        ((singularCochains M X).d n (n + 1) c) s =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        (singularDegreewiseContinuousFunctionIso M X n).hom c
          (s.comp (standardSimplexFace i)) := by
  calc
    _ = (degreewiseFunctionIso (TopCat.toSSet.obj X) M (n + 1)).hom
        ((singularCochains M X).d n (n + 1) c)
        ((singularSimplicesEquivContinuousMap X (n + 1)).symm s) :=
      singularDegreewiseContinuousFunctionIso_hom_apply M X _ s
    _ = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        (degreewiseFunctionIso (TopCat.toSSet.obj X) M n).hom c
          ((TopCat.toSSet.obj X).δ i
            ((singularSimplicesEquivContinuousMap X (n + 1)).symm s)) :=
      degreewiseFunctionIso_coboundary (TopCat.toSSet.obj X) M c _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [singularSimplicesEquivContinuousMap_symm_face]
      exact congrArg (fun v : M => ((-1 : ℤ) ^ i.val) • v)
        (singularDegreewiseContinuousFunctionIso_hom_apply M X c
          (s.comp (standardSimplexFace i))).symm

end StackMHS.Singular
