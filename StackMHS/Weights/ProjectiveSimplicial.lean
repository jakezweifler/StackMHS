module

public import StackMHS.Weights.ConvergenceCellSimplicialTop
public import StackMHS.Weights.ProjectiveDetector
public import StackMHS.Hodge.SchemeFunctor

/-!
# Highest weights for proper simplicial schemes

If Y is levelwise proper then Hⁱ(Y) has weights in [0,i]. On grᵂᵢ
restriction to the first two levels is invertible. In particular
grᵂₙ Hⁿ(Y) is the equalizer of the two face pullbacks on the corresponding
grades on Y₀ and Y₁. The argument allows singular levels.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) (Y : SimplicialObject (SchFT K))
    (hY : ∀ p : ℕ, IsProper (Y _⦋p⦌).π) {i w : ℤ}

include hY

/-- The sharp bound passes to the single-cell model. -/
theorem proper_level_bounds (p : ℕ) (q : ℤ) :
    WeightsBetween ((schemeFunctor s q).obj (op (Y _⦋p⦌))) 0 q := by
  have := hY p
  exact (WeightsBetween.of_bounds (X := of (schemeMHS s q (Y _⦋p⦌)))
    (a := 0) (scheme_weights s q _).1 (scheme_proper_upper s q _)).of_iso (singleIso s q _)

/-- The piece for level p is shifted cohomology of that level. -/
theorem proper_piece_bounds (p : ℕ) (i : ℤ) :
    WeightsBetween (of (cellMHS (piece Y p) s i)) 0 (i - p) :=
  (proper_level_bounds s Y hY p (i - p)).of_iso
    (pieceLevelIso s Y p (show (p : ℤ) + (i - p) = i by omega)).symm

theorem proper_mono_gradedRestriction_step (p : ℕ) (hw : i - p < w) :
    Mono (gradedRestriction s Y i w (Nat.le_succ p)) :=
  ((coneMiddle_exact s (inc Y (Nat.le_succ p)) i).map (grWeight w)).mono_g
    ((proper_piece_bounds s Y hY p i w (.inr hw)).eq_of_src _ _)

theorem proper_epi_gradedRestriction_step (p : ℕ) (hw : i + 1 - p < w) :
    Epi (gradedRestriction s Y i w (Nat.le_succ p)) :=
  ((coneRight_exact s (inc Y (Nat.le_succ p)) i rfl).map (grWeight w)).epi_f
    ((proper_piece_bounds s Y hY p (i + 1) w (.inr hw)).eq_of_tgt _ _)

/-- The wth grade of Hⁱ has stabilized as soon as more than i+1−w levels
have been retained. -/
theorem proper_isIso_gradedRestriction {k j : ℕ} (h : k ≤ j) (hw : i + 1 - k < w) :
    IsIso (gradedRestriction s Y i w h) := by
  induction h with
  | refl =>
    simp only [gradedRestriction, inc_refl, op_id]
    infer_instance
  | @step j h ih =>
    have hle : k ≤ j := h
    have hm : Mono (gradedRestriction s Y i w (Nat.le_succ j)) :=
      proper_mono_gradedRestriction_step s Y hY _ (by omega)
    have he : Epi (gradedRestriction s Y i w (Nat.le_succ j)) :=
      proper_epi_gradedRestriction_step s Y hY _ (by omega)
    have : IsIso (gradedRestriction s Y i w (Nat.le_succ j)) := isIso_of_mono_of_epi _
    rw [← gradedRestriction_comp s Y h (Nat.le_succ j)]
    infer_instance

/-- Properness of all levels gives the upper bound i on the total cohomology. -/
theorem proper_weight_bounds (i : ℤ) :
    WeightsBetween (of (simplicialMHS s i Y)) 0 i := by
  intro w hw
  have hz := proper_level_bounds s Y hY 0 i w hw
  rcases hw with hw | hw
  · exact WeightsBetween.of_bounds (X := of (simplicialMHS s i Y)) (a := 0)
      (simplicial_weight_bounds s i Y).1 (simplicial_weight_bounds s i Y).2 w (.inl hw)
  · let a := gradedRestriction s Y i w (show 1 ≤ stableLevel 0 i + 1 by omega)
    have : IsIso a := proper_isIso_gradedRestriction s Y hY _ (by omega)
    let ea := asIso a
    exact hz.of_iso (ea ≪≫ (grWeight w).mapIso ((cellFunctor s i).mapIso (zeroIso Y).op))

theorem proper_upper (i : ℤ) : (simplicialMHS s i Y).W i = ⊤ :=
  (proper_weight_bounds s Y hY i).upper _ le_rfl

variable (n : ℕ)

/-- The image on the highest grade consists of compatible classes on
the vertex scheme. -/
theorem proper_gradedEdge_exact :
    Mono (gradedEdge s Y n n) ∧
      ∃ h : gradedEdge s Y n n ≫ (gradedFace s Y n n 0 - gradedFace s Y n n 1) = 0,
        (ShortComplex.mk _ _ h).Exact :=
  gradedEdge_exact_of_restrictions s Y n n
    (proper_mono_gradedRestriction_step s Y hY 1 (by omega))
    (proper_isIso_gradedRestriction s Y hY _ (by omega))

theorem proper_gradedEdge_condition :
    gradedEdge s Y n n ≫ gradedFace s Y n n 0 =
      gradedEdge s Y n n ≫ gradedFace s Y n n 1 := by
  rw [← sub_eq_zero, ← Preadditive.comp_sub]
  exact (proper_gradedEdge_exact s Y hY n).2.choose

/-- The edge map exhibits the highest grade as an equalizer. -/
def properGradedEdgeIsLimit : IsLimit
    (Fork.ofι (gradedEdge s Y n n) (proper_gradedEdge_condition s Y hY n)) := by
  let S := ShortComplex.mk _ _ (proper_gradedEdge_exact s Y hY n).2.choose
  have hs : S.Exact := (proper_gradedEdge_exact s Y hY n).2.choose_spec
  have : Mono S.f := (proper_gradedEdge_exact s Y hY n).1
  exact Preadditive.isLimitForkOfKernelFork (f := gradedFace s Y n n 0)
    (g := gradedFace s Y n n 1) hs.fIsKernel

/-- The comparison on single cells. -/
def properTopGrWeightIso :
    (grWeight n).obj (of (simplicialMHS s n Y)) ≅
      equalizer (gradedFace s Y n n 0) (gradedFace s Y n n 1) :=
  (properGradedEdgeIsLimit s Y hY n).conePointUniqueUpToIso
    (limit.isLimit (parallelPair (gradedFace s Y n n 0) (gradedFace s Y n n 1)))

@[reassoc (attr := simp)]
theorem properTopGrWeightIso_hom_ι :
    (properTopGrWeightIso s Y hY n).hom ≫
      equalizer.ι (gradedFace s Y n n 0) (gradedFace s Y n n 1) = gradedEdge s Y n n :=
  IsLimit.conePointUniqueUpToIso_hom_comp (properGradedEdgeIsLimit s Y hY n)
    (limit.isLimit (parallelPair (gradedFace s Y n n 0) (gradedFace s Y n n 1)))
    WalkingParallelPair.zero

end StackMHS.Weights.SimplicialTower
