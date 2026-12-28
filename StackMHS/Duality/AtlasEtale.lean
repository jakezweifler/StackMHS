module

public import StackMHS.Duality.AtlasEtaleOpen
public import StackMHS.Duality.RelativeReynoldsCharts
public import StackMHS.Duality.EtaleTrace
import StackMHS.Betti.An.Etale

/-!
# Poincaré pairings and inversion on an étale atlas

The two closed immersions of the atlas and its overlap are proper pairs
when the object scheme and the source are proper. Inversion on the
overlap gives an isomorphism of its open pair and interchanges source
and target. Simultaneous pullback by inversion identifies the two mixed
pairings, without a connectedness or constant-degree hypothesis.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.Groupoid StackMHS.Betti.FiniteTransfer

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

/-- On the overlap the boundary is pulled back by either endpoint. -/
theorem arrows_truePair : SFT.TruePair A.overlapInclusion A.overlapOpen :=
  A.chart_truePair.of_pullback (SFT.isPullback_hom A.chartSource_square)
    (SFT.isPullback_hom A.interior_source_square)

/-- Restrict inversion to the closed divisor using the source square. -/
def overlapInverse :
    (arrows A.groupoid).closedSub A.overlapDivisor ⟶
      (arrows A.groupoid).closedSub A.overlapDivisor :=
  A.chartSource_square.lift (A.overlapInclusion ≫ (inverseIso A.groupoid).hom)
    A.chartTarget.left (by rw [Category.assoc, inverseIso_source, A.chartTarget_square.w])

@[reassoc] theorem overlapInverse_imm :
    A.overlapInverse ≫ A.overlapInclusion =
      A.overlapInclusion ≫ (inverseIso A.groupoid).hom :=
  A.chartSource_square.lift_fst ..

@[reassoc] theorem overlapInverse_source :
    A.overlapInverse ≫ A.chartSource.left = A.chartTarget.left :=
  A.chartSource_square.lift_snd ..

@[reassoc] theorem overlapInverse_target :
    A.overlapInverse ≫ A.chartTarget.left = A.chartSource.left := by
  rw [← cancel_mono A.chartInclusion, Category.assoc, ← A.chartTarget_square.w,
    ← Category.assoc, overlapInverse_imm, Category.assoc, inverseIso_target, A.chartSource_square.w]

theorem overlapInverse_involutive : A.overlapInverse ≫ A.overlapInverse = 𝟙 _ := by
  rw [← cancel_mono A.overlapInclusion, Category.assoc, overlapInverse_imm,
    overlapInverse_imm_assoc, Category.id_comp]
  exact (Category.assoc ..).trans
    ((congrArg (A.overlapInclusion ≫ ·) (inverseIso A.groupoid).hom_inv_id).trans
      (Category.comp_id _))

scoped instance overlapInverse_iso : IsIso A.overlapInverse :=
  ⟨⟨A.overlapInverse, A.overlapInverse_involutive, A.overlapInverse_involutive⟩⟩

section Dimension

variable [Smooth A.groupoid.objects.hom] [IsProper A.groupoid.objects.hom]
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
include hd

theorem chartPD : SFT.PDPair A.chartInclusion A.chartOpen d := by
  have : Smooth (objects A.groupoid).π := inferInstanceAs (Smooth A.groupoid.objects.hom)
  exact ⟨A.chart_truePair, inferInstanceAs (IsProper A.groupoid.objects.hom),
    A.chartOpen.smooth_π, fun x => (A.chartOpen.rdim_π x).trans (hd _)⟩

variable [IsProper (source A.groupoid).hom]

theorem overlapPD : SFT.PDPair A.overlapInclusion A.overlapOpen d := by
  have := (A.chartPD hd).proper
  have := (A.chartPD hd).smooth
  have hp : IsProper (arrows A.groupoid).π := by rw [← (source A.groupoid).over]; infer_instance
  exact ⟨A.arrows_truePair, hp, (source A.interior.groupoid).smooth_π,
    fun x => ((source A.interior.groupoid).rdim_π x).trans ((A.chartPD hd).dim _)⟩

end Dimension

variable (s : (Sp K).pt ℂ) {d : ℕ} {i m : ℤ} (h : i + m = 2 * (d : ℤ))

theorem inverse_pullPair_source (y : relCohom ℚ (A.chartInclusion.an s) m) :
    pullPairH s A.overlapInverse_imm.symm m (pullPairH s A.chartSource_square.w m y) =
      pullPairH s A.chartTarget_square.w m y := by
  simp only [pullPairH, relPullH_comp_apply, ← SFT.comp_an, inverseIso_source, overlapInverse_source]

theorem inverse_pull_target (x : cohom ℚ ((objects A.interior.groupoid).pt s) i) :
    pullH ℚ ((inverseIso A.interior.groupoid).hom.an s) i
      (pullH ℚ ((target A.interior.groupoid).an s) i x) =
      pullH ℚ ((source A.interior.groupoid).an s) i x := by
  rw [← pullH_comp_apply, ← SFT.comp_an, inverseIso_target]

private theorem bijective_inverse :
    Function.Bijective ((inverseIso A.interior.groupoid).hom.an s) := by
  have hi : Function.Involutive ((inverseIso A.interior.groupoid).hom.an s) := by
    intro x
    have e : (inverseIso A.interior.groupoid).hom ≫
        (inverseIso A.interior.groupoid).hom = 𝟙 _ :=
      (inverseIso A.interior.groupoid).hom_inv_id
    rw [← ContinuousMap.comp_apply, ← SFT.comp_an, e, SFT.id_an]
    rfl
  exact hi.bijective

variable [Smooth A.groupoid.objects.hom] [IsProper A.groupoid.objects.hom]
    [IsProper (source A.groupoid).hom] (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)

include hd in
/-- Inversion exchanges the two possible opposing pullbacks in the pairing. -/
theorem dualPair_swap (x : cohom ℚ ((objects A.interior.groupoid).pt s) i)
    (y : relCohom ℚ (A.chartInclusion.an s) m) :
    dualPair (A.overlapInclusion.an s) (A.overlapOpen.an s) d h
      (pullH ℚ ((source A.interior.groupoid).an s) i x) (pullPairH s A.chartTarget_square.w m y) =
    dualPair (A.overlapInclusion.an s) (A.overlapOpen.an s) d h
      (pullH ℚ ((target A.interior.groupoid).an s) i x) (pullPairH s A.chartSource_square.w m y) := by
  have p := (A.overlapPD hd).compactPair s
  have e := p.dualPair_relPullH h p _ _ (SFT.an_comm s A.overlapInverse_imm.symm)
    _ (SFT.an_comm s A.overlapOpen_inverse) (A.bijective_inverse s)
    ((inverseIso A.interior.groupoid).hom.hom.holIsoAt_an (inverseIso A.interior.groupoid).hom.over)
    (pullH ℚ ((target A.interior.groupoid).an s) i x) (pullPairH s A.chartSource_square.w m y)
  rw [← A.inverse_pullPair_source s, ← A.inverse_pull_target s]
  exact e

end StackMHS.Boundary.NCAtlas
