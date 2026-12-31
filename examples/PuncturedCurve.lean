module

public import examples.FinitePair
public import StackMHS.Duality.Filtered
public import StackMHS.Hodge.CompactSupportProper
public import StackMHS.Geometry.PD.Smooth

/-!
# A smooth curve with n punctures

Let X be a smooth connected projective complex curve, D a finite closed
subscheme and U its complement. The boundary complex consists of the
points of D, augmented over the single component of X. Poincaré duality
pairs H¹(U) with H¹(X,D). The latter has W₀ = H⁰(D) / constants and
weight-one quotient H¹(X).

The genus convention is topological, b₁(X) = 2g. The calculation also
works for n = 0, with natural subtraction n − 1 = 0. No splitting of
the mixed Hodge structure is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Boundary
open scoped StackMHS.Betti

namespace StackMHS.Examples.PuncturedCurve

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
    (TensorProduct.curry (pairing pair dimX).toLinearMap).IsPerfPair := by
  let p := (curvePair pair dimX).compactPair (Sp.pt s)
  have e : TensorProduct.curry (pairing pair dimX).toLinearMap =
      dualPair (R := ℚ) (b.an (Sp.pt s)) (j.an (Sp.pt s)) 1
        (show (1 : ℤ) + 1 = 2 * (1 : ℕ) by decide) :=
    LinearMap.ext fun x => LinearMap.ext fun y =>
      relativePoincareMHS_apply s (curvePair pair dimX) _ x y
  rw [e]
  exact (p.isInverse ℚ (X.mvFinite _) (D.mvFinite _) _).isPerfPair

/-- H̃⁰ of the boundary is the cokernel of the actual map H⁰(X) → H⁰(D).
Only degree zero of the boundary is needed, even for a nonreduced D. -/
def boundaryCohomology (u : D ⟶ X) :
    reducedCohomology (SmoothPair.branches s u).chains 0 (by decide) ≃ₗ[ℚ]
      (relativeMHS s 1 u).W 0 :=
  let B := TopBranches.ofMap (u.an (Sp.pt s))
  (HomologicalComplex.homologyMapIso B.dualIso 1).toLinearEquiv.trans
    ((TopBranches.oneCohomology _).trans (SmoothPair.oneEquiv s u))

/-- Duality on the actual classical singular groups. -/
def gradedComparison (Y : SchFT ℂ) (k : ℤ) :
    Filtered.Graded (H1 Y).W k ≃ₗ[ℚ] Filtered.Graded (schemeMHS s 1 Y).W k :=
  (MHSCat.forget.mapIso ((MHSCat.grWeight k).mapIso (classicalIso s 1 Y))).toLinearEquiv

/-- The geometric comparison to the library's augmented boundary chains. -/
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

/-- The projection H¹(X,D) → H¹(X) descends to an isomorphism on
weight one. Exactness puts every kernel class in the image of H⁰(D). -/
def relativeOneIso (u : D ⟶ X) [Finite (points D)] :
    MHSCat.of ((relativeMHS s 1 u).grWeight 1) ≅ MHSCat.of (schemeMHS s 1 X) := by
  let M := relativeMHS s 1 u
  let π := relativeProjection s 1 u
  let f := π.comp (M.isSub_W 1).inclusion
  have hker : Filtered.previous M.W 1 ≤ LinearMap.ker f.toLinearMap := by
    intro x hx
    exact ((scheme_pure s 1 X).below 0 (by decide)).le (π.mapW 0 ⟨x.val, hx, rfl⟩)
  let g := f.descQuotient (M.isSub_previous 1) hker
  have hi : Function.Injective g.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, ← le_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := (Filtered.previous M.W 1).mkQ_surjective x
    change π.toLinearMap y.val = 0 at hx
    obtain ⟨a, ha⟩ := ((relative_exact s 0 u rfl).2.2 y.val).mp hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change y.val ∈ M.W 0
    rw [← ha]
    exact (SmoothPair.delta s u a).property
  have := discrete_h1 (points D)
  have hs : Function.Surjective g.toLinearMap := by
    intro y
    let z : (schemeMHS s 1 X).W 1 := ⟨y, ((scheme_pure s 1 X).above 1 le_rfl).ge
      Submodule.mem_top⟩
    obtain ⟨x, hx⟩ := ((relative_weight_exact s 1 u rfl 1).1 z).mp (Subsingleton.elim _ _)
    exact ⟨(Filtered.previous M.W 1).mkQ x, congrArg Subtype.val hx⟩
  let φ : MHSCat.of (M.grWeight 1) ⟶ MHSCat.of (schemeMHS s 1 X) := MHSCat.ofHom g
  have := MHSCat.isIso_of_bijective φ ⟨hi, hs⟩
  exact asIso φ

/-- Taking the dual and twisting by −1 reverses a comparison. -/
def dualTwist {A B : MHSCat.{0}} (e : A ≅ B) :
    MHSCat.of (B.str.dual.twist (-1)) ≅ MHSCat.of (A.str.dual.twist (-1)) := by
  let f := MHSCat.ofHom ((MHSCat.hom e.hom).dual.twist (-1))
  have h := (MHSCat.isIso_iff_bijective e.hom).mp inferInstance
  have := MHSCat.isIso_of_bijective f ⟨LinearMap.dualMap_injective_of_surjective h.surjective,
    LinearMap.dualMap_surjective_of_injective h.injective⟩
  exact asIso f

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
    (dualTwist c).symm ≪≫ (poincareIso s X (r := 1) (m := 1) (by decide) dimX).symm ≪≫
    (classicalIso s 1 X).symm

include pair dimX in
theorem weight_one [Finite (points D)] :
    multiplicity U 1 = finrank ℚ (HsingQ (TopCat.of (points X)) 1) :=
  (MHSCat.forget.mapIso (weightOneIso pair dimX)).toLinearEquiv.finrank_eq

variable [PathConnectedSpace (points X)] [Finite (points D)]

include pair dimX in
theorem weight_two :
    multiplicity U 2 = Nat.card (points D) - 1 := by
  unfold multiplicity
  rw [(gradedComparison U 2).finrank_eq]
  let e := MHS.topWeightEquiv (d := 1) (pairing pair dimX) (perfect pair dimX)
    (SmoothPair.nonnegative s b 1 (-1) (by decide))
  exact e.finrank_eq.trans (Subspace.dual_finrank_eq.trans
    ((SmoothPair.one_finrank s b).trans (by rw [component_card])))

include pair dimX in
/-- The three graded dimensions and the first Betti number of U. -/
theorem weights (g n : ℕ) (genus : finrank ℚ (HsingQ (TopCat.of (points X)) 1) = 2 * g)
    (punctures : Nat.card (points D) = n) :
    multiplicity U 0 = 0 ∧ multiplicity U 1 = 2 * g ∧ multiplicity U 2 = n - 1 ∧
      finrank ℚ (HsingQ (TopCat.of (points U)) 1) = 2 * g + (n - 1) := by
  have h₀ := weight_zero pair
  have h₁ := (weight_one pair dimX).trans genus
  have h₂ := weight_two pair dimX
  rw [punctures] at h₂
  refine ⟨?_, h₁, h₂, ?_⟩
  · have e := graded_rank (H1 U) 0
    unfold multiplicity
    omega
  · rw [classical_total]
    have a := graded_rank (H1 U) 1
    have b := graded_rank (H1 U) 2
    unfold multiplicity at h₁ h₂
    rw [show (1 : ℤ) - 1 = 0 by rfl] at a
    rw [show (2 : ℤ) - 1 = 1 by rfl] at b
    omega

end StackMHS.Examples.PuncturedCurve
