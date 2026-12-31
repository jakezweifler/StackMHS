module

public import StackMHS.Boundary.FinitePair
public import StackMHS.Duality.Relative
public import StackMHS.Hodge.CompactSupportProper
public import StackMHS.Geometry.PD.Smooth

/-!
# First cohomology of open curves

For a smooth projective ambient curve and a finite closed complement, the
two positive weight grades are canonically identified with the cohomology
of the compact curve and the Tate twist of reduced boundary homology.
Connectedness is used only in the dimension formula for the boundary.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Boundary
open scoped StackMHS.Betti

namespace StackMHS.Boundary.OpenCurve

open StackMHS.Betti.First StackMHS.Boundary.FinitePair

local notation "s" => RingHom.id ℂ

variable {D U X : SchFT ℂ} {b : D ⟶ X} {j : U ⟶ X}
  [Smooth X.π] [IsProjective X.π] (pair : SFT.TruePair b j)
  (dimX : ∀ x, X.π.rdim x = 1)

local instance : IsQuasiProjective X.π := IsProjective.isQuasiProjective _

include pair dimX in
theorem curvePair : SFT.PDPair b j 1 := by
  have := pair.openImm
  exact { pair with
    proper := IsProjective.isProper _
    smooth := j.smooth_π
    dim := fun x => (j.rdim_π x).trans (dimX _) }

/-- Cup product and integration on this particular compactification. -/
def pairing : MHS.Hom ((schemeMHS s 1 U).tensor (relativeMHS s 1 b)) (MHS.tate (-1)) :=
  relativePoincareMHS s (curvePair pair dimX) (by decide)

theorem perfect :
    (TensorProduct.curry (pairing pair dimX).toLinearMap).IsPerfPair :=
  relativePoincareMHS_perfect s (curvePair pair dimX) (by decide)

/-- Identify the classical top grade with reduced homology of the augmented boundary. -/
def boundaryEquiv :
    Filtered.Graded (H1 U).W 2 ≃ₗ[ℚ]
      reducedHomology (SmoothPair.branches s b).chains 0 (by decide) := by
  have : FiniteDimensional ℚ ((SmoothPair.branches s b).chains.X
      (augmentedDegree 0 (by decide))) := SmoothPair.finite_chains s b 1
  exact (gradedComparison U 2).trans
    (topWeightBoundaryEquiv (SmoothPair.branches s b).chains
      (fun i => MHSCat.of (schemeMHS s i U)) (SmoothPair.relative s b) 1 0 (by decide)
      (pairing pair dimX) (boundaryCohomology b) (perfect pair dimX)
      (SmoothPair.nonnegative s b 1 (-1) (by decide)))

/-- The same map as an isomorphism with the Tate-twisted boundary. -/
def boundaryIso :
    letI := Module.Finite.equiv (boundaryEquiv pair dimX)
    MHSCat.of ((H1 U).grWeight 2) ≅
      MHSCat.of (MHS.tateSpace (reducedHomology (SmoothPair.branches s b).chains 0
        (by decide)) (-1)) :=
  letI := Module.Finite.equiv (boundaryEquiv pair dimX)
  topTateIso U (boundaryEquiv pair dimX)

include pair in
theorem weight_zero : finrank ℚ ((H1 U).W 0) = 0 := by
  have := pair.openImm
  have := j.smooth_π
  have : IsQuasiProjective U.π := by
    rw [← j.over]
    exact IsQuasiProjective.comp_isImmersion _ _
  rw [classical_rank, scheme_smooth_lower s 1 U 0 (by decide), finrank_bot]

/-- The weight-one Hodge structure comes from the compact curve. Compare
the two perfect pairings by identifying their compact-support sides. -/
def weightOneIso [Finite (points D)] :
    MHSCat.of ((H1 U).grWeight 1) ≅ MHSCat.of (H1 X) := by
  have := IsProjective.isProper X.π
  have : Nonempty (Compactification X) := ⟨Compactification.identity X⟩
  let p := pairing pair dimX
  let e : (1 : ℤ) + 1 = -2 * -1 := by decide
  let f := MHSCat.ofHom (p.grWeightPairing e).curryTate
  have hf : IsIso f := MHSCat.isIso_of_bijective f
    (p.isPerfPair_grWeightPairing e (perfect pair dimX)).bijective_left
  let c := relativeOneIso b ≪≫ (properSupportIso s 1 X).symm
  exact (MHSCat.grWeight 1).mapIso (classicalIso s 1 U) ≪≫ (@asIso _ _ _ _ f hf) ≪≫
    (MHS.dualTwist (-1) c).symm ≪≫ (poincareIso s X (r := 1) (m := 1) (by decide) dimX).symm ≪≫
    (classicalIso s 1 X).symm

include pair dimX in
theorem weight_one [Finite (points D)] :
    multiplicity U 1 = finrank ℚ (HsingQ (TopCat.of (points X)) 1) :=
  (MHSCat.forget.mapIso (weightOneIso pair dimX)).toLinearEquiv.finrank_eq

variable [PathConnectedSpace (points X)] [Finite (points D)]

include pair dimX in
theorem weight_two :
    multiplicity U 2 = Nat.card (points D) - 1 := by
  unfold StackMHS.Betti.First.multiplicity
  rw [(gradedComparison U 2).finrank_eq]
  let e := MHS.topWeightEquiv (d := 1) (pairing pair dimX) (perfect pair dimX)
    (SmoothPair.nonnegative s b 1 (-1) (by decide))
  exact e.finrank_eq.trans (Subspace.dual_finrank_eq.trans
    ((SmoothPair.one_finrank s b).trans (by rw [component_card])))

end StackMHS.Boundary.OpenCurve
