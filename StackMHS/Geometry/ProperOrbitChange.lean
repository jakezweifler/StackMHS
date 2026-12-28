module

public import StackMHS.Geometry.ProperOrbit
public import StackMHS.Betti.Point.ProdProperty
public import StackMHS.Descent.GroupoidFactor
public import StackMHS.Descent.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Changing the chart of an analytic groupoid

A fully faithful map of presentations induces a pullback square of
the joint endpoint maps. For a smooth surjection on objects, universal
closedness therefore descends by fpqc descent. On complex points
the map is an open quotient and the orbit spaces are homeomorphic.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Topology

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} {G H : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    (f : GroupoidScheme.Hom G H) (hf : ∀ T, (f.evaluation T).FullyFaithful)

private def overHom {T : SFT S} {U : Over S} [IsSFT U.hom] (x : T ⟶ ofOver U) :
    Over.mk T.π ⟶ U := Over.homMk x.hom x.over


include hf

/-- Pullback of the diagonal relation under a fully faithful map. -/
theorem isPullback_endpoints :
    IsPullback (endpoints G).hom f.mapArrows.left
      (SFT.prodMap (mapOver f.mapObjects) (mapOver f.mapObjects)).hom (endpoints H).hom := by
  change IsPullback (endpoints G).hom (mapOver f.mapArrows).hom _ _
  apply SFT.isPullback_hom
  refine IsPullback.mk' ?_ ?_ ?_
  · apply SFT.prod_ext
    · simp only [Category.assoc, SFT.prodMap_fst, endpoints, SFT.pair_fst_assoc, SFT.pair_fst]
      exact congrArg mapOver f.map_source.symm
    · simp only [Category.assoc, SFT.prodMap_snd, endpoints, SFT.pair_snd_assoc, SFT.pair_snd]
      exact congrArg mapOver f.map_target.symm
  · intro T a b h h'
    have hs := congrArg (· ≫ SFT.fst _ _) h
    have ht := congrArg (· ≫ SFT.snd _ _) h
    simp only [endpoints, Category.assoc, SFT.pair_fst, SFT.pair_snd] at hs ht
    have e := arrow_ext f hf (p := overHom (U := G.arrows) a)
      (q := overHom (U := G.arrows) b) (congrArg overHom hs) (congrArg overHom ht)
      (congrArg overHom h')
    exact SFT.Hom.ext (congrArg Over.Hom.left e)
  · intro T x y h
    have hs := congrArg (· ≫ SFT.fst _ _) h
    have ht := congrArg (· ≫ SFT.snd _ _) h
    simp only [endpoints, Category.assoc, SFT.pair_fst, SFT.pair_snd,
      SFT.prodMap_fst, SFT.prodMap_snd] at hs ht
    obtain ⟨z, ⟨hs, ht, hz⟩, _⟩ := lift_arrow f hf
      (overHom (U := G.objects) (x ≫ SFT.fst _ _))
      (overHom (U := G.objects) (x ≫ SFT.snd _ _))
      (overHom (U := H.arrows) y)
      (congrArg overHom ((Category.assoc _ _ _).trans hs).symm)
      (congrArg overHom ((Category.assoc _ _ _).trans ht).symm)
    refine ⟨(⟨z.left, Over.w z⟩ : T ⟶ arrows G), SFT.prod_ext ?_ ?_, ?_⟩
    · rw [Category.assoc, endpoints, SFT.pair_fst]
      exact SFT.Hom.ext (congrArg Over.Hom.left hs)
    · rw [Category.assoc, endpoints, SFT.pair_snd]
      exact SFT.Hom.ext (congrArg Over.Hom.left ht)
    · exact SFT.Hom.ext (congrArg Over.Hom.left hz)

variable [Smooth f.mapObjects.left] [Surjective f.mapObjects.left]

theorem universallyClosed_endpoints_iff :
    UniversallyClosed (endpoints G).hom ↔ UniversallyClosed (endpoints H).hom := by
  let a := mapOver f.mapObjects
  have : MorphismProperty.IsStableUnderComposition (@Surjective.{0} : MorphismProperty Scheme.{0}) :=
    ⟨fun _ _ ha hb => ⟨hb.surj.comp ha.surj⟩⟩
  have hs : Surjective (SFT.prodMap a a).hom :=
    SFT.prodMap_property (@Surjective) a a (inferInstanceAs (Surjective f.mapObjects.left))
      (inferInstanceAs (Surjective f.mapObjects.left))
  have hm : Smooth (SFT.prodMap a a).hom :=
    SFT.prodMap_property (@Smooth) a a (inferInstanceAs (Smooth f.mapObjects.left))
      (inferInstanceAs (Smooth f.mapObjects.left))
  exact MorphismProperty.iff_of_isPullback (P := @UniversallyClosed)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (isPullback_endpoints f hf) ⟨⟨hs, inferInstanceAs (Flat (SFT.prodMap a a).hom)⟩,
      inferInstanceAs (QuasiCompact (SFT.prodMap a a).hom)⟩

/-- A smooth surjective refinement preserves and reflects properness
of the endpoint map. -/
theorem proper_endpoints_iff :
    IsProper (endpoints G).hom ↔ IsProper (endpoints H).hom := by
  simp only [isProper_iff, universallyClosed_endpoints_iff f hf,
    show IsSeparated (endpoints G).hom by infer_instance,
    show IsSeparated (endpoints H).hom by infer_instance,
    show LocallyOfFiniteType (endpoints G).hom by infer_instance,
    show LocallyOfFiniteType (endpoints H).hom by infer_instance, true_and, and_true]

variable (s : S.pt ℂ)

/-- Smooth surjective refinements induce homeomorphic orbit spaces. -/
def orbitHomeomorph : Orbit G s ≃ₜ Orbit H s := by
  let a := mapOver f.mapObjects
  have : Surjective a.hom := inferInstanceAs (Surjective f.mapObjects.left)
  have : Smooth a.hom := inferInstanceAs (Smooth f.mapObjects.left)
  have ho : IsOpenMap (a.pt : (objects G).pt s → _) := a.hom.isOpenMap_an a.over
  have hq := (isQuotientMap_orbit H s).comp
    (ho.isQuotientMap (a.continuous_pt s) (SchemeDescent.an_surjective s a))
  have h : orbitSetoid G s = Setoid.ker (orbit H s ∘ a.pt) := by
    refine Setoid.ext fun x y => ?_
    change (∃ z : (arrows G).pt s, (source G).pt z = x ∧ (target G).pt z = y) ↔
      orbit H s (a.pt x) = orbit H s (a.pt y)
    rw [orbit_eq_iff]
    constructor
    · rintro ⟨z, rfl, rfl⟩
      refine ⟨(mapOver f.mapArrows).pt z, ?_, ?_⟩
      · exact congrArg (fun u => (mapOver u).pt z) f.map_source
      · exact congrArg (fun u => (mapOver u).pt z) f.map_target
    · rintro ⟨z, hs, ht⟩
      obtain ⟨b, ⟨hs, ht, _⟩, _⟩ := lift_arrow f hf
        (ptOverEquiv s G.objects x) (ptOverEquiv s G.objects y) (ptOverEquiv s H.arrows z)
        (congrArg (ptOverEquiv s H.objects) hs) (congrArg (ptOverEquiv s H.objects) ht)
      exact ⟨(ptOverEquiv s G.arrows).symm b, (ptOverEquiv s G.objects).injective hs,
        (ptOverEquiv s G.objects).injective ht⟩
  unfold Orbit
  rw [h]
  exact Topology.IsQuotientMap.homeomorph (f := ⟨_, hq.continuous⟩) hq

end StackMHS.Descent.Groupoid
