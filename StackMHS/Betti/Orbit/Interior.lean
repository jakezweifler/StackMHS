/-
Adapted from earlier local work in jakezweifler/moduli-of-curves.
Moduli/Nonvanishing/Betti/Descent/Interior.lean,
Git blob 799dbbe2f9ec443fa3cace3babaf3ed1031568d5.
-/
module

public import StackMHS.Betti.Orbit.OrbitRegular
public import StackMHS.Betti.Orbit.LocalToGlobal
public import StackMHS.Boundary.AtlasInterior
public import StackMHS.Geometry.ProperOrbitLocal
public import StackMHS.Geometry.ProperOrbitChange
public import StackMHS.Descent.GroupoidArrowLift
public import StackMHS.Betti.Finiteness
public import Mathlib.Topology.Metrizable.Urysohn

/-!
# Rational descent for the complement of a normal crossings atlas

The open part inherits the proper diagonal and the normalized cutoff
from the compactification. Compactness of the ambient quotient also
gives a second countable open subspace meeting every interior orbit.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Set Topology TopologicalSpace
open StackMHS.Descent.Groupoid StackMHS.Boundary
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice
open scoped StackMHS.Boundary.NCAtlas

namespace StackMHS.OrbitComparison

set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option backward.isDefEq.respectTransparency false

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

section Open

variable {G H : GroupoidScheme (Sp ℂ)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    (f : GroupoidScheme.Hom G H) [IsOpenImmersion f.mapObjects.left]
    (sq : IsPullback (mapOver f.mapArrows) (source G) (source H) (mapOver f.mapObjects))

include sq in
theorem open_lift (T : Over (Sp ℂ)) : UniqueLiftAt f T := by
  intro x y k hs ht
  have h : IsPullback f.mapArrows.left G.source.left H.source.left f.mapObjects.left :=
    SFT.isPullback_hom sq
  have e : k.left ≫ H.source.left = x.left ≫ f.mapObjects.left := congrArg Over.Hom.left hs
  let z : T ⟶ G.arrows := Over.homMk (h.lift _ _ e) (by
    rw [← Over.w G.source,← Category.assoc,h.lift_snd, Over.w])
  have ha : z ≫ f.mapArrows = k := Over.OverMorphism.ext (h.lift_fst _ _ e)
  have hz : z ≫ G.source = x := Over.OverMorphism.ext (h.lift_snd _ _ e)
  refine ⟨z,⟨hz,?_,ha⟩,?_⟩
  · apply Over.OverMorphism.ext
    apply (cancel_mono f.mapObjects.left).mp
    change (z ≫ G.target ≫ f.mapObjects).left = (y ≫ f.mapObjects).left
    rw [← f.map_target,← Category.assoc,ha,ht]
  · rintro z' ⟨hz',-,ha'⟩
    exact Over.OverMorphism.ext (h.hom_ext (congrArg Over.Hom.left (ha'.trans ha.symm))
      (congrArg Over.Hom.left (hz'.trans hz.symm)))

include sq in
theorem closed_on_open [UniversallyClosed (endpoints H).hom] :
    UniversallyClosed (endpoints G).hom :=
  MorphismProperty.of_isPullback (P := @UniversallyClosed)
    (isPullback_endpoints f fun T => fullyFaithful_of_uniqueLiftAt _ T
      (open_lift f sq T)).flip inferInstance

include sq in
/-- A relatively compact portion of a chart suffices to test the topology
of all orbits in an invariant open. -/
theorem orbit_second_countable [Etale (source G).hom] [Etale (source H).hom]
    [CompactSpace (Orbit H b)] : SecondCountableTopology (Orbit G b) := by
  let a := mapOver f.mapObjects
  have : IsOpenImmersion a.hom := inferInstanceAs (IsOpenImmersion f.mapObjects.left)
  have ha := a.isOpenEmbedding_pt b
  have := locallyCompactSpace_pt (objects H) b
  obtain ⟨L,hL,meet⟩ := exists_compact_orbit_cover H b
  let U : Set (space G b) := a.pt ⁻¹' interior L
  have ou : IsOpen U := isOpen_interior.preimage ha.continuous
  have : MetrizableSpace (space H b) := ((objects H).bettiRegular b).metrizable
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  have : SecondCountableTopology L := by
    let _ := metrizableSpaceMetric L
    infer_instance
  have : SecondCountableTopology U :=
    ((ha.isEmbedding.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ U))).codRestrict L
      fun x => interior_subset x.property).secondCountableTopology
  have q := isOpenQuotientMap_orbit G b
  have hq : IsOpenQuotientMap (orbit G b ∘ (Subtype.val : U → space G b)) := by
    refine ⟨?_,q.continuous.comp continuous_subtypeVal,q.isOpenMap.comp ou.isOpenMap_subtypeVal⟩
    intro w
    obtain ⟨x,rfl⟩ := q.surjective w
    obtain ⟨r,hr,ht⟩ := meet (a.pt x)
    obtain ⟨r',⟨ha',hs⟩,-⟩ := StackMHS.Betti.FiniteTransfer.cart b sq x r hr
    have he : a.pt ((target G).pt r') = (target H).pt r := by
      exact (congrArg (fun m => (mapOver m).pt r') f.map_target.symm).trans
        (congrArg (target H).pt ha')
    refine ⟨⟨(target G).pt r',show a.pt _ ∈ interior L by rw [he]; exact ht⟩,?_⟩
    exact ((orbit_source G b r').symm.trans (congrArg (orbit G b) hs))
  exact hq.secondCountableTopology

end Open

variable [UniversallyClosed (endpoints A.groupoid).hom] [CompactSpace (Orbit A.groupoid b)]
    [Smooth A.groupoid.objects.hom]

/-- Rational cohomological descent for the orbit projection of the open
complement. Neither the object scheme nor the open orbit space needs to be compact. -/
theorem interior_qiso : (invariantPull A.interior.groupoid b).Qiso := by
  have : Etale (source A.groupoid).hom := A.etaleSource
  have : Etale (source A.interior.groupoid).hom := A.interior_etale
  have := closed_on_open A.interiorHom A.interior_source_square
  have := orbit_second_countable A.interiorHom A.interior_source_square
  have := t2Space_orbit A.interior.groupoid b
  have := locallyCompactSpace_pt (objects A.interior.groupoid) b
  have := (isOpenQuotientMap_orbit A.interior.groupoid b).locallyCompactSpace
  have : MetrizableSpace (Orbit A.interior.groupoid b) := inferInstance
  have := locallyCompactSpace_pt (objects A.groupoid) b
  obtain ⟨_,hn⟩ := nerve_normalized A.groupoid b
  exact invariantPull_qiso A.interior.groupoid b ((objects A.interior.groupoid).bettiRegular b)
    (orbit_regular _ _) (hn.restrict A.interior_cartesian)

end StackMHS.OrbitComparison
