module

public import StackMHS.Weights.ConvergenceCellSimplicialEdge

/-!
# The top two weight grades are equalizers

Restriction from a simplicial separated finite-type scheme Y to Y₀
exhibits grᵂ_w Hⁿ(Y) as the equalizer of the two pullbacks to Y₁ for
w ≥ 2n−1. In particular this holds for both w = 2n and w = 2n−1. We use
the actual restriction and the cone exact sequence of the first two
levels. No smoothness, properness or cohomological descent is assumed.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open MHSCat

section Transport

variable {C : Type*} [Category* C] [Abelian C] {A B D : C}
  {S : ShortComplex C} (hs : S.Exact) [Mono S.f]
  (e₁ : A ≅ S.X₁) (e₂ : B ≅ S.X₂) (e₃ : D ≅ S.X₃) (f : A ⟶ B) (g : B ⟶ D)
  (hf : f = e₁.hom ≫ S.f ≫ e₂.inv) (hg : e₂.hom ≫ S.g = g ≫ e₃.hom)

include hs hf hg in
private theorem transport_kernel :
    Mono f ∧ ∃ h : f ≫ g = 0, (ShortComplex.mk f g h).Exact := by
  have hz : f ≫ g = 0 := by
    rw [hf, ← cancel_mono e₃.hom, Category.assoc, ← hg, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, S.zero, comp_zero, zero_comp]
  refine ⟨by rw [hf]; infer_instance, hz, ?_⟩
  apply ShortComplex.exact_of_iso _ hs
  exact (ShortComplex.isoMk e₁ e₂ e₃ (by
    change e₁.hom ≫ S.f = f ≫ e₂.hom
    rw [hf, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]) hg).symm

end Transport

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
  {X : SimplicialObject (SchFT K)} (Y : SimplicialObject (SchFT K))
  (n : ℕ) (w : ℤ)

/-- Graded pullback along either vertex map from Y₁ to Y₀. -/
abbrev gradedFace (j : Fin 2) :=
  (grWeight w).map ((schemeFunctor s n).map (Y.δ j).op)

/-- Restriction on the weight grade along the actual inclusion of level zero. -/
abbrev gradedEdge :
    (grWeight w).obj (MHSCat.of (simplicialMHS s n Y)) ⟶
      (grWeight w).obj ((schemeFunctor s n).obj (op (Y _⦋0⦌))) :=
  gradedRestriction s Y n w (show 1 ≤ stableLevel 0 n + 1 by omega) ≫
    (grWeight w).map ((cellFunctor s n).map (zeroIso Y).hom.op)

@[reassoc]
theorem gradedEdge_naturality (f : X ⟶ Y) :
    (grWeight w).map ((simplicialFunctor s n).map (Quiver.Hom.op f)) ≫ gradedEdge s X n w =
      gradedEdge s Y n w ≫
        (grWeight w).map ((schemeFunctor s n).map (f.app (op ⦋0⦌)).op) := by
  let F := cellFunctor s n ⋙ grWeight w
  let h : 1 ≤ stableLevel 0 n + 1 := by omega
  have ha : F.map (atStage f (stableLevel 0 n + 1)).op ≫ F.map (inc X h).op =
      F.map (inc Y h).op ≫ F.map (atStage f 1).op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, inc_naturality]
  have hb : F.map (map 0 f).op ≫ F.map (zeroIso X).hom.op =
      F.map (zeroIso Y).hom.op ≫ F.map (Cell.singleMap (f.app (op ⦋0⦌))).op := by
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, zeroIso_natural]
  change F.map (atStage f (stableLevel 0 n + 1)).op ≫
      F.map (inc X h).op ≫ F.map (zeroIso X).hom.op =
    (F.map (inc Y h).op ≫ F.map (zeroIso Y).hom.op) ≫
      F.map (Cell.singleMap (f.app (op ⦋0⦌))).op
  erw [← Category.assoc, ha, Category.assoc, hb, Category.assoc]
  rfl

/-- The sign in the difference is determined by the alternating face convention. -/
theorem gradedFace_sub :
    gradedFace s Y n w 0 - gradedFace s Y n w 1 =
      (grWeight w).map ((row s Y n).d 0 1) := by
  have e : (row s Y n).d 0 1 =
      (schemeFunctor s n).map (Y.δ (0 : Fin 2)).op -
        (schemeFunctor s n).map (Y.δ (1 : Fin 2)).op := by
    refine (row_d s Y 0 n).trans ?_
    change (∑ j : Fin 2, (-1 : ℤ) ^ j.val • (schemeFunctor s n).map (Y.δ j).op) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
      pow_one, neg_one_smul, sub_eq_add_neg]
  exact ((grWeight w).map_sub).symm.trans (congrArg (grWeight w).map e.symm)

omit [Geo.Mixed] in
theorem two_le_stableLevels (n : ℕ) : 2 ≤ stableLevel 0 n + 1 := by
  unfold stableLevel
  omega

theorem gradedEdge_factor :
    gradedEdge s Y n w =
      gradedRestriction s Y n w (two_le_stableLevels n) ≫
        gradedRestriction s Y n w (Nat.le_succ 1) ≫
          (grWeight w).map ((cellFunctor s n).map (zeroIso Y).hom.op) := by
  exact (congrArg (· ≫ (grWeight w).map ((cellFunctor s n).map (zeroIso Y).hom.op))
    (gradedRestriction_comp (i := n) (w := w) s Y (Nat.le_succ 1)
      (two_le_stableLevels n)).symm).trans (Category.assoc _ _ _)

/-- Once restriction to the two-level truncation is invertible and
restriction from that truncation to the vertices is monic, the first
connecting map computes the image of the vertex restriction. -/
theorem gradedEdge_exact_of_restrictions
    (hmono : Mono (gradedRestriction s Y n w (Nat.le_succ 1)))
    (hiso : IsIso (gradedRestriction s Y n w (two_le_stableLevels n))) :
    Mono (gradedEdge s Y n w) ∧
      ∃ h : gradedEdge s Y n w ≫ (gradedFace s Y n w 0 - gradedFace s Y n w 1) = 0,
        (ShortComplex.mk _ _ h).Exact := by
  let S := (coneRight s (inc Y (Nat.le_succ 1)) n rfl).map (grWeight w)
  have hs : S.Exact := (coneRight_exact s (inc Y (Nat.le_succ 1)) n rfl).map (grWeight w)
  have hm : Mono S.f := hmono
  let a := gradedRestriction s Y n w (two_le_stableLevels n)
  have ha : IsIso a := hiso
  let e₁ := asIso a
  let e₂ := (grWeight w).mapIso ((cellFunctor s n).mapIso (zeroIso Y).op).symm
  let e₃ := (grWeight w).mapIso (pieceLevelIso s Y 1
    (show ((1 : ℕ) : ℤ) + n = n + (1 : ℤ) by omega))
  refine transport_kernel hs e₁ e₂ e₃ _ _ (gradedEdge_factor s Y n w) ?_
  rw [gradedFace_sub]
  exact ((grWeight w).map_comp _ _).symm.trans
    ((congrArg (grWeight w).map (delta_first s Y n)).trans ((grWeight w).map_comp _ _))

/-- On the indicated weight grades, restriction is injective and its image
is the kernel of the two-face difference. -/
theorem gradedEdge_exact (hw : 2 * (n : ℤ) - 1 ≤ w) :
    Mono (gradedEdge s Y n w) ∧
      ∃ h : gradedEdge s Y n w ≫ (gradedFace s Y n w 0 - gradedFace s Y n w 1) = 0,
        (ShortComplex.mk _ _ h).Exact :=
  gradedEdge_exact_of_restrictions s Y n w
    (mono_gradedRestriction_step s Y 1 (by omega))
    (isIso_gradedRestriction s Y _ (by omega))

variable (hw : 2 * (n : ℤ) - 1 ≤ w)

include hw in
theorem gradedEdge_condition :
    gradedEdge s Y n w ≫ gradedFace s Y n w 0 =
      gradedEdge s Y n w ≫ gradedFace s Y n w 1 := by
  rw [← sub_eq_zero, ← Preadditive.comp_sub]
  exact (gradedEdge_exact s Y n w hw).2.choose

/-- In the top two weights the actual restriction to vertices is an equalizer. -/
def gradedEdgeIsLimit : IsLimit (Fork.ofι (gradedEdge s Y n w) (gradedEdge_condition s Y n w hw)) := by
  let S := ShortComplex.mk _ _ (gradedEdge_exact s Y n w hw).2.choose
  have hs : S.Exact := (gradedEdge_exact s Y n w hw).2.choose_spec
  have : Mono S.f := (gradedEdge_exact s Y n w hw).1
  exact Preadditive.isLimitForkOfKernelFork (f := gradedFace s Y n w 0)
    (g := gradedFace s Y n w 1) hs.fIsKernel

/-- Canonical isomorphism with the equalizer of the two face pullbacks. -/
def topGrWeightIso :
    (grWeight w).obj (MHSCat.of (simplicialMHS s n Y)) ≅
      equalizer (gradedFace s Y n w 0) (gradedFace s Y n w 1) :=
  (gradedEdgeIsLimit s Y n w hw).conePointUniqueUpToIso (limit.isLimit (parallelPair (gradedFace s Y n w 0) (gradedFace s Y n w 1)))

@[reassoc (attr := simp)]
theorem topGrWeightIso_hom_ι :
    (topGrWeightIso s Y n w hw).hom ≫ equalizer.ι (gradedFace s Y n w 0) (gradedFace s Y n w 1) =
      gradedEdge s Y n w :=
  IsLimit.conePointUniqueUpToIso_hom_comp (gradedEdgeIsLimit s Y n w hw)
    (limit.isLimit (parallelPair (gradedFace s Y n w 0) (gradedFace s Y n w 1))) WalkingParallelPair.zero

end StackMHS.Weights.SimplicialTower
