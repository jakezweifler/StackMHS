module

public import StackMHS.Duality.AtlasEtale
public import StackMHS.Duality.AtlasEtaleDegree
public import StackMHS.Duality.EtaleLocalTrace
public import StackMHS.Duality.Filtered

/-!
# Adjoint Reynolds operators for a finite étale presentation

On each invariant degree locus, adjunction changes the two normalized
transfers into pullbacks on the overlap, with the same degree factor.
Inversion on the overlap interchanges these pairings. Adding the local
identities removes the assumption that the source degree is constant.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.Groupoid StackMHS.Betti.FiniteTransfer
open scoped TensorProduct

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper A.groupoid.objects.hom]
    [IsProper (source A.groupoid).hom]
    (s : K →+* ℂ) {d : ℕ} {i m : ℤ} (h : i + m = 2 * (d : ℤ))
    (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    (x : cohom ℚ ((objects A.interior.groupoid).pt (Sp.pt s)) i)
    (y : relCohom ℚ (A.chartInclusion.an (Sp.pt s)) m)

include hd

theorem localPair_swap {Y : SchFT K} (f : Y ⟶ objects A.groupoid)
    [IsProper f.hom] [Etale f.hom]
    (hi : ∀ z, Nat.card (fiber (Sp.pt s) f ((source A.groupoid).pt z)) =
      Nat.card (fiber (Sp.pt s) f ((target A.groupoid).pt z))) :
    localPair (pullback.fst (source A.groupoid) f) s h A.overlapInclusion A.overlapOpen
      (pullH ℚ ((source A.interior.groupoid).an (Sp.pt s)) i x)
      (pullPairH (Sp.pt s) A.chartTarget_square.w m y) =
    localPair (pullback.fst (source A.groupoid) f) s h A.overlapInclusion A.overlapOpen
      (pullH ℚ ((target A.interior.groupoid).an (Sp.pt s)) i x)
      (pullPairH (Sp.pt s) A.chartSource_square.w m y) := by
  have pb := (IsPullback.of_hasPullback (source A.groupoid) f).flip
  have := proper_of_cart pb
  have := etale_of_cart pb
  rw [← A.inverse_pullPair_source (Sp.pt s), ← A.inverse_pull_target (Sp.pt s)]
  refine localPair_invariant s h (A.overlapPD hd) _ _ _ _ _ A.overlapOpen_inverse
    (inverseIso A.interior.groupoid).hom_inv_id ?_ _ _
  intro z
  rw [card_fiber_cart _ pb, card_fiber_cart _ pb, ← SFT.pt_comp, inverseIso_source, hi]

/-- Adjointness of the two averages on ordinary and relative cohomology. -/
theorem dualPair_reynolds :
    dualPair (A.chartInclusion.an (Sp.pt s)) (A.chartOpen.an (Sp.pt s)) d h
      (transferH (Sp.pt s) (source A.interior.groupoid) i
        (pullH ℚ ((target A.interior.groupoid).an (Sp.pt s)) i x)) y =
    dualPair (A.chartInclusion.an (Sp.pt s)) (A.chartOpen.an (Sp.pt s)) d h x
      (relativeH (Sp.pt s) A.chartSource_square m
        (pullPairH (Sp.pt s) A.chartTarget_square.w m y)) := by
  obtain ⟨ι, hι, Y, f, hp, he, hs, n, hn, hi⟩ := A.exists_source_partition (Sp.pt s)
  rw [← sum_localPair s h (A.chartPD hd) f hp he hs,
    ← sum_localPair s h (A.chartPD hd) f hp he hs]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply mul_left_cancel₀ (show ((n a + 1 : ℕ) : ℚ) ≠ 0 by positivity)
  rw [local_ordinary_adjunction A.chartSource_square A.interior_source_square (f a)
      (A.chartPD hd) (A.overlapPD hd) s h (hn a),
    local_relative_adjunction A.chartSource_square A.interior_source_square (f a)
      (A.chartPD hd) (A.overlapPD hd) s h (hn a),
    A.localPair_swap s h hd x y (f a) (hi a)]

end StackMHS.Boundary.NCAtlas

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) {U X D : SchFT K}
    {b : D ⟶ X} {j : U ⟶ X} {d : ℕ} {r m : ℤ}
    (P : SFT.PDPair b j d) (h : r + m = 2 * (d : ℤ))

/-- Perfectness on a fixed proper pair, with no choice of compact support model. -/
theorem relativePoincareMHS_perfect :
    (TensorProduct.curry (relativePoincareMHS s P h).toLinearMap).IsPerfPair := by
  have he : TensorProduct.curry (relativePoincareMHS s P h).toLinearMap =
      dualPair (R := ℚ) (b.an (Sp.pt s)) (j.an (Sp.pt s)) d h :=
    LinearMap.ext fun x => LinearMap.ext fun y => relativePoincareMHS_apply s P h x y
  rw [he]
  exact ((P.compactPair (Sp.pt s)).isInverse ℚ
    (X.mvFinite (Sp.pt s)) (D.mvFinite (Sp.pt s)) h).isPerfPair

end StackMHS.Betti
