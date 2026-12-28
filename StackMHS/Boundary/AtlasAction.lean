module

public import StackMHS.Boundary.AtlasActionCartesian
public import StackMHS.Boundary.AtlasInterior
public import StackMHS.Geometry.Smooth.Dimension

/-!
# The normal crossings atlas of a finite quotient compactification

Use the action groupoid on the given compactification, with its reduced
closed complement. No labelling of the branches is required. The action
on the closed complement and the original action on the open are each
isomorphic, over the ambient action, to the corresponding restrictions
of the atlas. In particular the relative presentation used by the
normal crossings construction is the original compactifying pair.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids Stacks.Divisors
open StackMHS.FiniteAction StackMHS.Descent.Groupoid StackMHS.Boundary

namespace StackMHS.Compactification.Action

variable {K : Type} [Field K] {G : Type} [Group G] [Finite G]
    {U : SchFT K} {X : Compactification U} {a : G →* End U}
    (r : X.Action a) (hD : IsNormalCrossingsDivisor X.ideal)

omit [Finite G] in
/-- The action preserves the ideal of the reduced complement. -/
theorem ncInvariant : IsInvariantClosedSubscheme (groupoid r.ambient) X.ideal := by
  rw [← X.ker_inclusion]
  exact invariant_ker r.boundary r.ambient X.inclusion r.boundary_comm

/-- The canonical atlas with self-intersections and branch permutations allowed. -/
abbrev ncAtlas : NCAtlas (Sp K) where
  groupoid := groupoid r.ambient
  locallyNoetherian := inferInstanceAs (IsLocallyNoetherian X.ambient.X)
  etaleSource := inferInstance
  etaleTarget := by
    have := groupoidInverse_left_isIso (groupoid r.ambient)
    rw [show (groupoid r.ambient).target.left = (groupoid r.ambient).inverse.left ≫
      (groupoid r.ambient).source.left from
      congrArg Over.Hom.left (groupoid r.ambient).source_inverse.symm]
    infer_instance
  divisor := X.ideal
  reduced := inferInstanceAs (IsReduced (Scheme.IdealSheafData.vanishingIdeal X.closed).subscheme)
  normalCrossings := hD
  invariant := r.ncInvariant

instance ncObjectsSFT : IsSFT (r.ncAtlas hD).groupoid.objects.hom := X.ambient.sft

instance ncArrowsSFT : IsSFT (r.ncAtlas hD).groupoid.arrows.hom := arrowsSFT r.ambient

instance ncObjectsSmooth [Smooth X.ambient.π] :
    Smooth (r.ncAtlas hD).groupoid.objects.hom := inferInstanceAs (Smooth X.ambient.π)

/-- The boundary action groupoid is the full restriction to the closed divisor. -/
theorem exists_ncBoundaryIso :
    ∃ i : presentation r.boundary ≅ (r.ncAtlas hD).divisorPresentation,
      i.hom ≫ (r.ncAtlas hD).presentationPair.hom = r.presentationPair.hom := by
  let A := r.ncAtlas hD
  have : Mono (hom r.boundary r.ambient (MonoidHom.id G) X.inclusion r.boundary_comm).mapObjects := (Over.forget _).mono_of_mono_map
    (inferInstanceAs (Mono X.inclusion.hom))
  apply Presentation.exists_iso_of_embeddings r.presentationPair.hom A.presentationPair.hom
    (fullyFaithfulOfSource (hom r.boundary r.ambient (MonoidHom.id G) X.inclusion
      r.boundary_comm) (mapArrows_pullback _ _ _))
    (restrictionFullyFaithful A.restriction) (eqToIso A.restriction.objects_eq).symm
  change (eqToIso A.restriction.objects_eq).inv ≫ A.restriction.hom.mapObjects = A.restricting
  rw [A.restriction.mapObjects_eq]
  exact (eqToIso A.restriction.objects_eq).inv_hom_id_assoc _

/-- Strict comparison of the relative groupoid presentations, identity on the ambient. -/
def ncPairIso : r.presentationPair ≅ (r.ncAtlas hD).presentationPair :=
  Arrow.isoMk' _ _ (r.exists_ncBoundaryIso hD).choose (Iso.refl _)
    ((r.exists_ncBoundaryIso hD).choose_spec.trans (Category.comp_id _).symm)

/-- The same comparison in the category in which relative cohomology is defined. -/
def ncLocalizedPairIso :
    (Presentation.Pair.project _).obj r.presentationPair ≅
      (Presentation.Pair.project _).obj (r.ncAtlas hD).presentationPair :=
  (Presentation.Pair.project _).mapIso (r.ncPairIso hD)

/-- The inclusion of the original open action groupoid. -/
abbrev openActionMap : presentation a ⟶ presentation r.ambient :=
  presentationMap a r.ambient (MonoidHom.id G) X.j (fun g => (r.comm g).symm)

theorem ncOpenRange :
    Set.range X.j.hom = Set.range (r.ncAtlas hD).interiorHom.mapObjects.left := by
  change Set.range X.j.hom = Set.range (Scheme.Opens.ι (X := X.ambient.X) X.ideal.support.compl)
  rw [Scheme.Opens.range_ι]
  change _ = (X.ideal.support : Set X.ambient.X)ᶜ
  rw [← X.ideal.range_subschemeι]
  change _ = (Set.range X.inclusion.hom)ᶜ
  rw [X.range_inclusion, compl_compl]

private theorem over_iso {S : Scheme.{0}} {D E M : Over S} (u : D ⟶ M) (v : E ⟶ M)
    [IsOpenImmersion u.left] [IsOpenImmersion v.left] (h : Set.range u.left = Set.range v.left) :
    ∃ e : D ≅ E, e.hom ≫ v = u := by
  let e := IsOpenImmersion.isoOfRangeEq u.left v.left h
  have he : e.hom ≫ v.left = u.left := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  refine ⟨Over.isoMk e (by rw [← Over.w v, ← Category.assoc, he, Over.w]), ?_⟩
  exact Over.OverMorphism.ext he

/-- The chart of the original open coincides with the complement in the atlas. -/
theorem exists_ncInteriorIso :
    ∃ i : presentation a ≅ (r.ncAtlas hD).interior,
      i.hom ≫ (show (r.ncAtlas hD).interior ⟶ presentation r.ambient from
        (r.ncAtlas hD).interiorHom) = r.openActionMap := by
  let A := r.ncAtlas hD
  have : Mono (hom a r.ambient (MonoidHom.id G) X.j (fun g => (r.comm g).symm)).mapObjects := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono X.j.hom))
  have : IsOpenImmersion A.interiorHom.mapObjects.left := A.interior_objects_open
  have : Mono A.interiorHom.mapObjects := (Over.forget _).mono_of_mono_map
    (inferInstanceAs (Mono A.interiorHom.mapObjects.left))
  have h : IsPullback A.interiorHom.mapArrows A.interior.groupoid.source
      A.groupoid.source A.interiorHom.mapObjects :=
    IsPullback.of_map (Over.forget _) A.interiorHom.map_source
      (SFT.isPullback_hom A.interior_source_square)
  let u : base U ⟶ A.groupoid.objects := over X.j
  have : IsOpenImmersion u.left := inferInstanceAs (IsOpenImmersion X.j.hom)
  obtain ⟨v, hv⟩ := over_iso u
    A.interiorHom.mapObjects (r.ncOpenRange hD)
  apply Presentation.exists_iso_of_embeddings r.openActionMap
    (show A.interior ⟶ presentation r.ambient from A.interiorHom)
    (fullyFaithfulOfSource (hom a r.ambient (MonoidHom.id G) X.j
      (fun g => (r.comm g).symm)) (mapArrows_pullback _ _ _))
    (fullyFaithfulOfSource A.interiorHom h) v
  exact hv

def ncInteriorIso : presentation a ≅ (r.ncAtlas hD).interior :=
  (r.exists_ncInteriorIso hD).choose

@[reassoc] theorem ncInteriorIso_hom :
    (r.ncInteriorIso hD).hom ≫ (show (r.ncAtlas hD).interior ⟶ presentation r.ambient from
      (r.ncAtlas hD).interiorHom) = r.openActionMap :=
  (r.exists_ncInteriorIso hD).choose_spec

/-- Comparison of open presentations in the localization. -/
def ncLocalizedInteriorIso :
    (Presentation.project _).obj (presentation a) ≅
      (Presentation.project _).obj (r.ncAtlas hD).interior :=
  (Presentation.project _).mapIso (r.ncInteriorIso hD)

end StackMHS.Compactification.Action
