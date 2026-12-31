/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Descent/Patch.lean,
Git blob 34c74a402af651d7d15d02df48f93c0905578ae2.
-/
module

public import StackMHS.Betti.Orbit.FixedGerms
public import StackMHS.Duality.GermProjection

/-!
# Patching invariant cochains on the orbit space

Patch germs upstairs, then apply the normalized projection. Only a
degreewise projection is used. It need not respect the differential.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids Set Topology Filter
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti (Zone)
open TopologicalSpace

namespace StackMHS.OrbitComparison

set_option maxHeartbeats 800000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)

/-- The usual complex of germs has flabby terms. -/
theorem flabby_cochains (X : Type) [TopologicalSpace X] [MetrizableSpace X] :
    Betti.FlabbyCx (fun x : X => eval x) :=
  Zone.flabby_ord (A := ℚ) (S := univ) (.id X) .id (fun _ => trivial) (fun x _ => ⟨x,rfl⟩)

abbrev rep (q : Orbit G b) : space G b := Quotient.out q

theorem orbit_rep (q : Orbit G b) : orbit G b (rep G b q) = q := Quotient.out_eq q

abbrev stalkMap (q : Orbit G b) := germMap G b (rep G b q)

variable {h : Faces (nerve G)} {c : (cochains (level b (nerve G) 0)).E 0}
    (hn : Normalized b h c)

include hn in
/-- Project a possibly non-invariant cochain onto the invariant part.
The projection preserves agreement with any fixed cochain at a whole orbit. -/
theorem project_at_orbits {i : ℤ} (u : (cochains (space G b)).E i) :
    ∃ v : (fixedCx G b).E i, ∀ (x : space G b) (a : (fixedCx G b).E i),
      (∀ y, orbit G b y = orbit G b x →
        (eval y).f i u = (eval y).f i ((forgetFixed G b).f i a)) →
      (germMap G b x).f i v = (germMap G b x).f i a := by
  let P := StackMHS.Betti.GermSum.project hn i
  obtain ⟨w,hw⟩ := (homeo_pull_bijective (objHomeo G b) i).surjective
    (P ((objPull G b).f i u))
  have hw' : (objPull G b).f i w = P ((objPull G b).f i u) := hw
  have hfix : w ∈ objFixed G b i := (objPull_fixed G b w).mp (hw'.symm ▸ project_fixed hn _)
  refine ⟨(objFixed G b).sub w hfix, fun x a ha => (germMap_eq G b x _ _).mpr ?_⟩
  let z := (forgetFixed G b).f i a
  have hz : P ((objPull G b).f i z) = (objPull G b).f i z :=
    project_id hn ((objPull_fixed G b z).mpr ((objFixed G b).val_mem a))
  let W := {y | orbit G b y ≠ orbit G b x}
  have e : support (u-z) ⊆ W := by
    intro y hy he
    exact hy (by rw [map_sub,ha y he]; exact sub_self _)
  have hf := (objHomeo G b).isLocalHomeomorph
  have hd (v : (cochains (space G b)).E i) :
      support ((objPull G b).f i v) = objHomeo G b ⁻¹' support v :=
    support_pull_eq _ hf v
  have hm : support (P ((objPull G b).f i (u-z))) ⊆ objHomeo G b ⁻¹' W := by
    apply support_project hn
    · intro r
      change orbit G b (objHomeo G b (tip _ _ r)) ≠ orbit G b x →
        orbit G b (objHomeo G b (drop _ _ 0 r)) ≠ orbit G b x
      rw [objHomeo_drop, objHomeo_tip, orbit_source]
      exact id
    · rw [hd]
      exact preimage_mono e
  rw [map_sub,map_sub,hz,← hw',← map_sub,hd] at hm
  have hwz : support (w-z) ⊆ W := (objHomeo G b).surjective.preimage_subset_preimage_iff.mp hm
  have hzx := (notMem_support (w-z) x).mp (fun hx => hwz hx rfl)
  rw [map_sub,sub_eq_zero] at hzx
  exact hzx

variable [Etale (source G).hom]

theorem move_rep {i : ℤ} (x : space G b) {a d : (fixedCx G b).E i}
    (e : (stalkMap G b (orbit G b x)).f i a = (stalkMap G b (orbit G b x)).f i d) :
    (eval x).f i ((forgetFixed G b).f i a) = (eval x).f i ((forgetFixed G b).f i d) :=
  (germMap_eq G b x _ _).mp
    (germMap_same G b _ e x (orbit_rep G b _).symm)

variable [MetrizableSpace (space G b)]

include hn in
theorem flabby_fixed : Betti.FlabbyCx (stalkMap G b) where
  bound := by
    refine ⟨0,fun i hi => ?_⟩
    have : Subsingleton ((cochains (space G b)).E i) := Zone.isGE i hi
    exact (Sections.val_injective _ _ i).subsingleton
  surj _ i := germMap_surj G b _ i
  detect e := Sections.val_injective _ _ _ (StackMHS.Betti.GermSum.ext fun x =>
    move_rep G b x (e _))
  openEq {i} {a d} {q} e := by
    have he := eventually_eval_eq ((germMap_eq G b _ _ _).mp e)
    have ho := (isOpenQuotientMap_orbit G b).isOpenMap
    obtain ⟨V,hV,o,hx⟩ := mem_nhds_iff.mp he
    filter_upwards [(ho _ o).mem_nhds (show q ∈ orbit G b '' V from
      ⟨_,hx,orbit_rep G b q⟩)] with r hr
    obtain ⟨y,hy,rfl⟩ := hr
    exact germMap_same G b y ((germMap_eq G b y _ _).mpr (hV hy)) _ (orbit_rep G b _)
  patch {i} t {U} o loc := by
    choose a ha using fun q => germMap_surj G b (rep G b q) i (t q)
    let w (x : space G b) := (eval x).f i ((forgetFixed G b).f i (a (orbit G b x)))
    obtain ⟨u,hu⟩ := (flabby_cochains (space G b)).patch w
        (o.preimage (isQuotientMap_orbit G b).continuous) (by
      intro x hx
      obtain ⟨d,hd⟩ := loc _ hx
      refine ⟨(forgetFixed G b).f i d, ?_⟩
      filter_upwards [(isQuotientMap_orbit G b).continuous.continuousAt.eventually hd] with y hy
      exact move_rep G b y (hy.trans (ha _).symm))
    obtain ⟨v,hv⟩ := project_at_orbits G b hn u
    refine ⟨v,fun q hq => (hv (rep G b q) (a q) ?_).trans (ha q)⟩
    intro y hy
    rw [orbit_rep] at hy
    exact (hu y (show orbit G b y ∈ U by rwa [hy])).trans (by unfold w; rw [hy])

end StackMHS.OrbitComparison
