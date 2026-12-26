module

public import StackMHS.Hodge.Scheme
public import StackMHS.Weights.ProjectiveChart
public import StackMHS.Weights.ProjectiveLeray
public import StackMHS.Weights.Purity
public import StackMHS.Weights.SupportedProper
import StackMHS.Betti.SheafComparison

/-!
# Lowest weights on a smooth open via restriction

For an SNC compactification j : U → X, the image of the actual singular
pullback Hⁱ(X) → Hⁱ(U) equals Wᵢ Hⁱ(U). The geometric weight criterion
identifies this step with the image from τ≤0 Rj_*ℚ. Punctured analytic
charts identify that truncation with ℚ on X. The singular–sheaf comparison
and its naturality transport the assertion back to rational cohomology.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (B : SNC K)

/-- In the sheaf model, the first Leray step is the image of restriction. -/
theorem snc_leray_iff (x : sheafCohom ℚ (B.U.pt (Sp.pt s)) i) :
    ((Geo.anSites s).map B.j).LerayWeight
      (((Geo.anSites s).constants ℚ).obj B.U) i i x ↔
        x ∈ Set.range ((sheafPull ℚ (B.j.an (Sp.pt s))).H i) := by
  let j := B.j.an (Sp.pt s)
  let f := TopSite.map j
  let C := Cx.single 0 ℚ
  let u := CxSh.Arrow.const f (.id C)
  exact Weights.Leray.lerayWeight_iff_range f u rfl (fun _ => Cx.single.isGE)
    (fun _ => Cx.single.isLE)
    (Weights.Leray.adjoint_qiso j C (Geometry.snc_connected_preimages B (Sp.pt s))) i x

/-- Compatibility of the singular and sheaf images of restriction. -/
private theorem range_iff_sheaf {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hx : BettiRegular X) (hy : BettiRegular Y) (f : C(Y,X)) (x : cohom ℚ Y i) :
    x ∈ Set.range ((pull ℚ f).H i) ↔
      betSh ℚ Y i x ∈ Set.range ((sheafPull ℚ f).H i) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨betSh ℚ X i a, ((hy.betSh_eq ..).mpr ((hx.zig_betSh a).pull f)).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨shBet ℚ X i a, hy.bijective_betSh.injective ?_⟩
    exact ((hy.betSh_eq ..).mpr ((hx.zig_shBet a).pull f)).trans ha

/-- The lowest weight on the smooth open equals the image of the
cohomology of its smooth projective compactification. -/
theorem snc_weight_eq_range :
    (schemeMHS s i B.U).W i = LinearMap.range (schemePull s i B.j).toLinearMap := by
  unfold schemeMHS singularMHS
  rw [MHS.transport_W, cellMHS_W]
  ext x
  obtain ⟨y, rfl⟩ := (Cell.singleB (Sp.pt s) ℚ i B.U).surjective x
  rw [Submodule.mem_map_equiv]
  simp only [LinearEquiv.symm_apply_apply]
  rw [Cell.sn_single_mem_W s (algebraMap ℚ ℂ) i i B
    ((B.U.bettiRegular (Sp.pt s)).zig_betSh _), snc_leray_iff]
  exact (range_iff_sheaf i (B.bar.bettiRegular (Sp.pt s)) (B.U.bettiRegular (Sp.pt s))
    (B.j.an (Sp.pt s)) _).symm

/-- Classes coming by pullback from any proper scheme lie in Wᵢ. -/
theorem range_le_weight_of_proper {U X : SchFT K} [IsProper X.π] (f : U ⟶ X) :
    LinearMap.range (schemePull s i f).toLinearMap ≤ (schemeMHS s i U).W i := by
  rw [← Submodule.map_top, ← scheme_proper_upper s i X]
  exact (schemePull s i f).mapW i

/-- A compactification-independent characterization of the lowest
weight on a smooth quasi-projective scheme. One proper source suffices
for each class, and it can even be taken smooth projective. -/
theorem smooth_mem_weight_iff_from_proper (U : SchFT K) [Smooth U.π] [IsQuasiProjective U.π]
    (x : cohom ℚ (U.pt (Sp.pt s)) i) :
    x ∈ (schemeMHS s i U).W i ↔
      ∃ (X : SchFT K) (f : U ⟶ X), IsProper X.π ∧
        x ∈ LinearMap.range (schemePull s i f).toLinearMap := by
  constructor
  · let : CharZero K := s.charZero
    obtain ⟨A,rfl,_⟩ := Geometry.denseCompactification U
    rw [snc_weight_eq_range]
    exact fun h => ⟨A.bar, A.j, inferInstance, h⟩
  · rintro ⟨X,f,h,hx⟩
    exact range_le_weight_of_proper s i f hx

end StackMHS.Betti

namespace StackMHS.MHSCat

variable {A B : MHSCat} (f : A ⟶ B) (w : ℤ)
    (hr : B.str.W w = LinearMap.range (hom f).toLinearMap)

/-- The coimage of a map whose range is a weight step is canonically
isomorphic to that step. -/
def coimageWeightIso : of (hom f).coimage ≅ (weight w).obj B := by
  let g := ((hom f).liftSub (B.str.isSub_W w) hr.ge).descQuotient (hom f).isSub_ker
    (by intro x hx; exact Subtype.ext (show (hom f).toLinearMap x = 0 from hx))
  have : IsIso (ofHom g) := by
    apply (isIso_iff_bijective _).mpr
    constructor
    · intro x y h
      obtain ⟨x,rfl⟩ := (LinearMap.ker (hom f).toLinearMap).mkQ_surjective x
      obtain ⟨y,rfl⟩ := (LinearMap.ker (hom f).toLinearMap).mkQ_surjective y
      apply (hom f).coimageToImage_bijective.injective
      exact Subtype.ext (congrArg (fun t : B.str.W w => t.val) h)
    · intro y
      obtain ⟨x,hx⟩ := hr.le y.property
      exact ⟨(LinearMap.ker (hom f).toLinearMap).mkQ x, Subtype.ext hx⟩
  exact @asIso _ _ _ _ (ofHom g) this

@[reassoc]
theorem coimageWeightIso_ι :
    ofHom (hom f).isSub_ker.projection ≫ (coimageWeightIso f w hr).hom ≫ (weightι w).app B = f :=
  hom_ext (LinearMap.ext fun _ => rfl)

/-- The natural projection is invertible on the first nonzero weight. -/
def lowestWeightIso (h : B.str.W (w - 1) = ⊥) :
    (weight w).obj B ≅ (grWeight w).obj B :=
  have : IsIso ((grWeightπ w).app B) :=
    (weightSequence_shortExact w B).isIso_g_iff.mpr ((isZero_weight_iff B _).mpr h)
  asIso ((grWeightπ w).app B)

end StackMHS.MHSCat

namespace StackMHS.Betti

open MHSCat

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (B : SNC K)

/-- Lowest ordinary weight as a quotient of cohomology of the compactification. -/
def sncWeightIso : of (schemePull s i B.j).coimage ≅
    (weight i).obj (of (schemeMHS s i B.U)) :=
  coimageWeightIso (ofHom (schemePull s i B.j)) i (snc_weight_eq_range s i B)

/-- Lowest ordinary weight grade as the same quotient. -/
def sncGrWeightIso : of (schemePull s i B.j).coimage ≅
    (grWeight i).obj (of (schemeMHS s i B.U)) := by
  have := IsProjective.isQuasiProjective B.bar.π
  have : IsQuasiProjective B.U.π := by
    rw [← B.j.over]
    exact IsQuasiProjective.comp_isImmersion _ _
  exact sncWeightIso s i B ≪≫ lowestWeightIso i (scheme_smooth_lower s i B.U _ (by omega))

abbrev sncWeightProjection :
    of (schemeMHS s i B.bar) ⟶ (weight i).obj (of (schemeMHS s i B.U)) :=
  ofHom (schemePull s i B.j).isSub_ker.projection ≫ (sncWeightIso s i B).hom

abbrev sncGrWeightProjection :
    of (schemeMHS s i B.bar) ⟶ (grWeight i).obj (of (schemeMHS s i B.U)) :=
  ofHom (schemePull s i B.j).isSub_ker.projection ≫ (sncGrWeightIso s i B).hom

@[reassoc]
theorem sncWeightProjection_ι :
    sncWeightProjection s i B ≫ (weightι i).app (of (schemeMHS s i B.U)) =
      ofHom (schemePull s i B.j) :=
  hom_ext (LinearMap.ext fun _ => rfl)

theorem sncGrWeightProjection_eq :
    sncGrWeightProjection s i B =
      sncWeightProjection s i B ≫ (grWeightπ i).app (of (schemeMHS s i B.U)) :=
  (Category.assoc _ _ _).symm

instance sncWeightProjection_epi : Epi (sncWeightProjection s i B) := by
  have : Epi (ofHom (schemePull s i B.j).isSub_ker.projection) :=
    (MHSCat.epi_iff_surjective _).mpr (LinearMap.ker (schemePull s i B.j).toLinearMap).mkQ_surjective
  unfold sncWeightProjection
  infer_instance

instance sncGrWeightProjection_epi : Epi (sncGrWeightProjection s i B) := by
  have : Epi (ofHom (schemePull s i B.j).isSub_ker.projection) :=
    (MHSCat.epi_iff_surjective _).mpr (LinearMap.ker (schemePull s i B.j).toLinearMap).mkQ_surjective
  unfold sncGrWeightProjection
  infer_instance

theorem sncGrWeightProjection_ker :
    LinearMap.ker (hom (sncGrWeightProjection s i B)).toLinearMap =
      LinearMap.ker (schemePull s i B.j).toLinearMap := by
  let f := (hom (sncGrWeightIso s i B).hom).toLinearMap
  have hi : Function.Injective f :=
    ((isIso_iff_bijective (sncGrWeightIso s i B).hom).mp inferInstance).injective
  change LinearMap.ker (f.comp (LinearMap.ker (schemePull s i B.j).toLinearMap).mkQ) = _
  rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hi, Submodule.comap_bot, Submodule.ker_mkQ]

variable {B} {B' : SNC K}

@[reassoc]
theorem sncWeightProjection_natural (u : B ⟶ B') :
    ofHom (schemePull s i u.bar) ≫ sncWeightProjection s i B =
      sncWeightProjection s i B' ≫ (weight i).map (ofHom (schemePull s i u.U)) := by
  apply (cancel_mono ((weightι i).app (of (schemeMHS s i B.U)))).mp
  rw [Category.assoc, sncWeightProjection_ι, Category.assoc, (weightι i).naturality,
    Functor.id_map, ← Category.assoc (sncWeightProjection s i B'), sncWeightProjection_ι]
  exact (singularPull_comp s i B.j u.bar).symm.trans
    ((congrArg (singularPull s i) u.comm.symm).trans (singularPull_comp s i u.U B'.j))

@[reassoc]
theorem sncGrWeightProjection_natural (u : B ⟶ B') :
    ofHom (schemePull s i u.bar) ≫ sncGrWeightProjection s i B =
      sncGrWeightProjection s i B' ≫ (grWeight i).map (ofHom (schemePull s i u.U)) := by
  rw [sncGrWeightProjection_eq, sncGrWeightProjection_eq, ← Category.assoc,
    sncWeightProjection_natural, Category.assoc, (grWeightπ i).naturality]
  simp only [sncWeightProjection, Category.assoc]

end StackMHS.Betti
