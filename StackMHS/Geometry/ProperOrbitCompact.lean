module

public import StackMHS.Geometry.ProperOrbitRelation
public import StackMHS.Geometry.ProperOrbitIncidence
public import StackMHS.Geometry.ProperOrbitLocal
public import StackMHS.Geometry.EtaleAtlas

/-!
# Compactness of the analytic orbit space of a proper DM stack

For a quasi-projective étale chart U, choose a compactification P
and a single integer n large enough to list every orbit with repetitions.
The tuples in Pⁿ containing an entire orbit form a closed subset.
Indeed the complement of the incidence locus has open image in X × Pⁿ,
so the complement of that image is closed, and universal closedness of
the stack then applies. A finite subcover argument proves compactness
of the analytic orbit space, without compactness of U or properness of
the source of the groupoid.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS

local notation "s₀" => Sp.pt (RingHom.id ℂ)

namespace Descent.AtlasRelation

variable {B : BigFppfSite.{0}} {hS : B.Contains (Sp ℂ)}
    (X : AlgebraicStacks.{0,w} B (Sp ℂ) hS)
    {U R : Over (Sp ℂ)} [IsSFT U.hom] [IsSFT R.hom]
    (hU : B.Contains U.left) (hR : B.Contains R.left)
    (p : schemeStack.{0,w} B (Sp ℂ) hS (Space.schemeSiteObject B hS hU) ⟶ X)
    (he : IsRelativelyEtale B (Sp ℂ) hS p.hom)
    (hsur : Stack.IsSurjective B (Sp ℂ) hS p)
    (e : SchemeModel.RepresentsRelation hU hR p.hom)

set_option maxHeartbeats 2000000 in
/-- A quasi-projective étale presentation of a universally closed stack
over ℂ has compact analytic orbit space. -/
theorem compactSpace_orbit [IsQuasiProjective U.hom]
    (hp : AlgebraicStacks.UniversallyClosed B (Sp ℂ) hS (structureMorphism B (Sp ℂ) hS X)) :
    let hsm := (isRelativelySmooth_of_isRelativelyEtale B (Sp ℂ) hS p.hom he).2
    let hs := (pointsMap_surjective_iff_isRelativelySurjective.{0,w,0} B (Sp ℂ) hS p he.1).mp hsur
    let G := (SchemeModel.ofAtlas X.property hU hR p.hom he.1 hsm hs e).schemes.derealization
    CompactSpace (Orbit G s₀) := by
  intro hsm hs G
  have : Etale (source G).hom := source_etale X.property hU p.hom he hR hs e
  have : CompactSpace (arrows G).X := QuasiCompact.compactSpace_of_compactSpace (arrows G).π
  have : IsQuasiProjective (objects G).π := inferInstanceAs (IsQuasiProjective U.hom)
  obtain ⟨P⟩ := Compactification.exists_of_quasiProjective (objects G)
  obtain ⟨n, hn⟩ := exists_orbit_enumeration G s₀
  let T := P.ambient.power n
  have : CompactSpace T.X := QuasiCompact.compactSpace_of_compactSpace T.π
  have hT : B.Contains T.X := (Scheme.size_le_of_locallyOfFiniteType T.π).trans_lt hS
  obtain ⟨E, hE, hsub, hm⟩ := exists_closed_projection X hU p
    (EtaleAtlas.smooth_of_etale X p he) hsur hp (T := Over.mk T.π) hT
    (incidence P.j n) (isClosed_incidence P.j n)
  refine compactSpace_orbit_of_tuples G s₀ P.j n E hE ?_ ?_
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := hsub hz
    exact coordinate_mem_of_incidence P.j n ha
  · intro x
    obtain ⟨y, hy⟩ := hn x
    refine ⟨y, ?_, fun i => (hy _).mpr ⟨i, rfl⟩⟩
    let t := SFT.powerPt (fun i => P.j.pt (y i))
    let a := SFT.pairPt x t
    have hx : (SFT.fst (objects G) T).hom a.val.support = x.val.support := by
      rw [← Scheme.pt.support_pt, ← SFT.pt_val, SFT.fst_pairPt]
    have ht : (SFT.snd (objects G) T).hom a.val.support = t.val.support := by
      rw [← Scheme.pt.support_pt, ← SFT.pt_val, SFT.snd_pairPt]
    change t.val.support ∈ E
    rw [← ht]
    refine hm a.val.support ?_
    intro z htz hq
    apply incidence_of_enumeration n G P.j x y hy z (htz.trans ht)
    exact exists_arrow_of_chartPoints_eq X hU hR p he.1 hsm hs e _ _
      ((congrArg (chartPoints X hU p) hx.symm).trans hq.symm)

end Descent.AtlasRelation

namespace DMStack

variable {B : BigFppfSite.{0}} {hS : B.Contains (Sp ℂ)}
    (X : DMStack.{w} B (Sp ℂ) hS)
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS (structureMorphism B (Sp ℂ) hS X.obj.algebraicStack))

include hp

set_option maxHeartbeats 1200000 in
/-- A proper DM stack over ℂ admits an affine étale presentation
with proper diagonal relation and compact analytic orbit space.
Smoothness of the stack passes to the chart. -/
theorem exists_properOrbitModel :
    ∃ D : SchemeModel X.obj.stack,
      let G := D.schemes.derealization
      IsAffine D.schemes.objects.left ∧ IsAffine D.schemes.arrows.left ∧
      Etale (source G).hom ∧ AlgebraicGeometry.IsProper (endpoints G).hom ∧
      CompactSpace (Orbit G s₀) ∧
      (AlgebraicStacks.IsSmooth B (Sp ℂ) hS (structureMorphism B (Sp ℂ) hS X.obj.algebraicStack) →
        Smooth (objects G).π) := by
  let Y := X.obj.algebraicStack
  obtain ⟨W, a, ha, he, hs⟩ := EtaleAtlas.exists_affine Y
    (FiniteTypeAtlas.compact Y X.property.1) X.property.2.1
  let U : Over (Sp ℂ) := Over.mk (B.inclusion.map W.hom)
  have hU : B.Contains U.left := W.left.property
  have : IsAffine U.left := ha
  have : LocallyOfFiniteType U.hom :=
    FiniteTypeAtlas.chart_lft Y X.property.1.1 a (EtaleAtlas.smooth_of_etale Y a he)
  have : IsSFT U.hom := {}
  have : IsQuasiProjective U.hom := IsQuasiProjective.of_affine U.hom
  have hΔ := Descent.AtlasRelation.affine_diagonal Y X.property.2.1 X.property.2.2
  obtain ⟨R, hR, hr, haR, ⟨e⟩⟩ :=
    Descent.AtlasRelation.exists_affine_sft Y.property hU a.hom he hΔ
  have hsur := (pointsMap_surjective_iff_isRelativelySurjective.{0,w,0} B (Sp ℂ) hS a he.1).mp hs
  have hsm := (isRelativelySmooth_of_isRelativelyEtale B (Sp ℂ) hS a.hom he).2
  exact ⟨SchemeModel.ofAtlas Y.property hU hR a.hom he.1 hsm hsur e,
    ha, haR, Descent.AtlasRelation.source_etale Y.property hU a.hom he hR hsur e,
    Descent.AtlasRelation.proper_endpoints Y hU hR a he.1 hsm hsur e X.property.2.2,
    Descent.AtlasRelation.compactSpace_orbit Y hU hR a he hs e hp.2.2,
    fun h => EtaleAtlas.chart_smooth Y h a he⟩

/-- In the analytic presentation there is a compact subset of the
objects whose interior meets every orbit. -/
theorem exists_compact_orbit_cover :
    ∃ D : SchemeModel X.obj.stack,
      let G := D.schemes.derealization
      IsLocalHomeomorph ((source G).pt : (arrows G).pt s₀ → _) ∧
      IsLocalHomeomorph ((target G).pt : (arrows G).pt s₀ → _) ∧
      IsProperMap (fun r : (arrows G).pt s₀ => ((source G).pt r, (target G).pt r)) ∧
      ∃ L : Set ((objects G).pt s₀), IsCompact L ∧
        ∀ x : (objects G).pt s₀, ∃ a : (arrows G).pt s₀,
          (source G).pt a = x ∧ (target G).pt a ∈ interior L := by
  obtain ⟨D, _, _, he, hpr, hc, _⟩ := exists_properOrbitModel X hp
  let G := D.schemes.derealization
  have := locallyCompactSpace_pt (objects G) s₀
  exact ⟨D, isLocalHomeomorph_source G s₀, isLocalHomeomorph_target G s₀,
    isProperMap_endpoints G s₀, Descent.Groupoid.exists_compact_orbit_cover G s₀⟩

end DMStack

end StackMHS
