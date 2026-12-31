module

public import examples.PuncturedCurve
public import StackMHS.Geometry.PD.Line
public import StackMHS.Geometry.PD.An

/-!
# The multiplicative group

Use the Laurent polynomial scheme, its standard open immersion into ℙ¹,
and the reduced closed complement. We check that precisely the centers of
the two affine charts are missing. The boundary calculation gives the
dimension of the top grade. The independent positive-loop calculation on
ℂˣ then fixes the rational generator of the Tate line.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.Boundary
open scoped StackMHS.Betti

namespace StackMHS.Examples.MultiplicativeGroup

local notation "s" => RingHom.id ℂ
local notation "z" => Sp.pt s

abbrev line := SFT.pline (Sp ℂ)

/-- The inclusion via the coordinate on the first chart. -/
def inclusion : Gm ℂ ⟶ line := Gm.toA1 ℂ ≫ SFT.plineChart ℂ 0

instance : IsOpenImmersion inclusion.hom := by
  rw [inclusion, SFT.comp_hom]
  infer_instance

def ideal : line.X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal inclusion.hom.opensRange.compl

abbrev boundary := line.closedSub ideal

def divisor : boundary ⟶ line := line.closedImm ideal

theorem pair : SFT.TruePair divisor inclusion := inclusion.truePair_vanishingIdeal

/-- The image of the torus is the overlap of the standard charts. -/
theorem overlap :
    Set.range inclusion.hom = (ProjectiveLine.chart (Sp ℂ) 0 : Set (ProjectiveLine (Sp ℂ))) ∩
      (ProjectiveLine.chart (Sp ℂ) 1 : Set (ProjectiveLine (Sp ℂ))) := by
  have h : Set.range (Gm.toA1 ℂ).hom =
      (SFT.plineChart ℂ 0).hom ⁻¹' (ProjectiveLine.chart (Sp ℂ) 1 : Set (ProjectiveLine (Sp ℂ))) := by
    change ((Gm.toA1 ℂ).hom.opensRange : Set (A1 ℂ).X) =
      ((ProjectiveLine.ofPoly ℂ 0 ⁻¹ᵁ ProjectiveLine.chart (Sp ℂ) 1) : Set (Sp (Polynomial ℂ)))
    rw [Gm.opensRange_toA1, ProjectiveLine.preimage_ofPoly ℂ zero_ne_one]
    rfl
  change Set.range ((SFT.plineChart ℂ 0).hom ∘ (Gm.toA1 ℂ).hom) = _
  erw [Set.range_comp, h, Set.image_preimage_eq_inter_range, SFT.range_plineChart, Set.inter_comm]

/-- The two chart centers, i.e. zero and infinity. -/
def pole (i : Fin 2) : points line :=
  ⟨ProjectiveLine.mkPt i z 0, ProjectiveLine.π_pt_mkPt i z 0⟩

theorem pole_injective : Function.Injective pole := by
  intro i j h
  by_contra hij
  have hv : ProjectiveLine.mkPt i z 0 = ProjectiveLine.mkPt j z 0 := congrArg Subtype.val h
  simpa using ((ProjectiveLine.mkPt_eq_iff hij z z 0 0).mp hv).2

theorem boundary_points : Set.range (divisor.an z) = Set.range pole := by
  have e := pair.range_an z
  rw [SFT.Hom.range_an z inclusion, overlap] at e
  rw [← compl_compl (Set.range (divisor.an z)), ← e]
  ext x
  change ¬(x.val.support ∈ ProjectiveLine.chart (Sp ℂ) 0 ∧
    x.val.support ∈ ProjectiveLine.chart (Sp ℂ) 1) ↔ ∃ i, pole i = x
  constructor
  · have aux {i j : Fin 2} (hij : i ≠ j) (h : x.val.support ∉ ProjectiveLine.chart (Sp ℂ) j) :
        pole i = x := by
      apply Subtype.ext
      have eq := ProjectiveLine.eq_center_pt_of_notMem x.val hij h
      have hx : (ProjectiveLine.π (Sp ℂ)).pt x.val = z := x.property
      rw [hx, ProjectiveLine.center_pt] at eq
      exact eq.symm
    intro h
    by_cases h₀ : x.val.support ∈ ProjectiveLine.chart (Sp ℂ) 0
    · exact ⟨0, aux zero_ne_one (fun h₁ => h ⟨h₀, h₁⟩)⟩
    · exact ⟨1, aux one_ne_zero h₀⟩
  · rintro ⟨i, rfl⟩ ⟨h₀, h₁⟩
    fin_cases i
    · exact not_isUnit_zero ((ProjectiveLine.support_mkPt_iff zero_ne_one z 0).mp h₁)
    · exact not_isUnit_zero ((ProjectiveLine.support_mkPt_iff one_ne_zero z 0).mp h₀)

def twoPoints : points boundary ≃ Fin 2 :=
  (Equiv.ofInjective _ (pair.closed_an z).injective).trans
    ((Set.equivOfEq boundary_points).trans (Equiv.ofInjective _ pole_injective).symm)

local instance : Finite (points boundary) := Finite.of_equiv _ twoPoints.symm
local instance : PathConnectedSpace (points line) := SFT.pline_pathConnected z

/-- The boundary isomorphism on the actual open scheme. -/
def boundaryComparison :
    Filtered.Graded (H1 (Gm ℂ)).W 2 ≃ₗ[ℚ]
      reducedHomology (SmoothPair.branches s divisor).chains 0 (by decide) :=
  PuncturedCurve.boundaryEquiv pair SFT.rdim_pline

theorem top_dimension : multiplicity (Gm ℂ) 2 = 1 := by
  rw [PuncturedCurve.weight_two pair SFT.rdim_pline, Nat.card_congr twoPoints,
    Nat.card_fin]

theorem reduced_dimension :
    finrank ℚ (reducedHomology (SmoothPair.branches s divisor).chains 0 (by decide)) = 1 :=
  boundaryComparison.finrank_eq.symm.trans top_dimension

/-- Evaluation on the positive loop in ℂˣ. -/
def loop : HsingQ (TopCat.of (points (Gm ℂ))) 1 ≃ₗ[ℚ] ℚ :=
  (Singular.cohomEquiv _ _).trans (SFT.PlineH.loopEquiv z ℚ)

theorem weight_one_bot : (H1 (Gm ℂ)).W 1 = ⊥ := by
  have h := graded_rank (H1 (Gm ℂ)) 2
  rw [← classical_total, loop.finrank_eq, finrank_self,
    show (2 : ℤ) - 1 = 1 by rfl, show finrank ℚ (Filtered.Graded (H1 (Gm ℂ)).W 2) = 1
      from top_dimension] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

theorem weight_two_top : (H1 (Gm ℂ)).W 2 = ⊤ := by
  rw [H1, classicalMHS, MHS.transport_W, show (schemeMHS s (↑(1 : ℕ)) (Gm ℂ)).W 2 = ⊤ from
    (scheme_weights s 1 _).2, Submodule.map_top, LinearMap.range_eq_top.mpr
    (Singular.cohomEquiv _ _).symm.surjective]

/-- Projection H¹ → gr² is invertible, with its mixed Hodge structure. -/
def projectionIso :
    MHSCat.of (H1 (Gm ℂ)) ≅ MHSCat.of ((H1 (Gm ℂ)).grWeight 2) := by
  let M := H1 (Gm ℂ)
  let p := M.projectTopWeight 2 weight_two_top
  have hinj : Function.Injective p.toLinearMap := by
    intro x y h
    have hp := (MHS.weightProjection_bijective_of_bot M 2 weight_one_bot).injective
    exact congrArg Subtype.val (hp (a₁ := ⟨x, weight_two_top.ge Submodule.mem_top⟩)
      (a₂ := ⟨y, weight_two_top.ge Submodule.mem_top⟩) h)
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom p)
    ⟨hinj, M.projectTopWeight_surjective 2 weight_two_top⟩
  exact asIso (MHSCat.ofHom p)

/-- The top-weight line on rational singular cohomology is ℚ(−1). -/
def topWeight :
    MHSCat.of ((H1 (Gm ℂ)).grWeight 2) ≅ MHSCat.of (MHS.tate (-1)) :=
  topTateIso _ ((MHSCat.forget.mapIso projectionIso.symm).toLinearEquiv.trans loop)

/-- In fact this accounts for all of H¹. -/
def cohomology : MHSCat.of (H1 (Gm ℂ)) ≅ MHSCat.of (MHS.tate (-1)) :=
  projectionIso ≪≫ topWeight

/-- This is the geometric loop normalization, including its rational scale. -/
theorem cohomology_apply (x : HsingQ (TopCat.of (points (Gm ℂ))) 1) :
    MHSCat.hom cohomology.hom x = loop x := by
  let e := (MHSCat.forget.mapIso projectionIso).toLinearEquiv
  exact congrArg loop (e.symm_apply_apply x)

/-- Recover genus zero for this compactification from the weight-one comparison. -/
theorem projective_line :
    finrank ℚ (HsingQ (TopCat.of (points line)) 1) = 0 := by
  rw [← PuncturedCurve.weight_one pair SFT.rdim_pline]
  have e := graded_rank (H1 (Gm ℂ)) 1
  have h : finrank ℚ ((H1 (Gm ℂ)).W 1) = 0 := Submodule.finrank_eq_zero.mpr weight_one_bot
  unfold multiplicity
  omega

end StackMHS.Examples.MultiplicativeGroup
