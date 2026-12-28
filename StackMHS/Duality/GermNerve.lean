module

public import StackMHS.Duality.GermRestriction
public import StackMHS.Geometry.ProperOrbit
public import StackMHS.Betti.FiniteTransferNerve

/-!
# Rational descent on a compact orbit space

A proper joint map of arrows and compact orbit space suffice. First
obtain a compact subset of the objects meeting every orbit. Then transport
it through the object and arrow isomorphisms of the scheme nerve, construct
a normalized cutoff, and apply this to arbitrary cartesian restrictions.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open StackMHS.Descent StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Betti.GermSum

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (s : S.pt ℂ)

def objHomeo : level s (nerve G) 0 ≃ₜ (objects G).pt s :=
  TopCat.homeoOfIso ((SFT.anFunctor s).mapIso (objectsIso G))

def arrHomeo : level s (nerve G) 1 ≃ₜ (arrows G).pt s :=
  TopCat.homeoOfIso ((SFT.anFunctor s).mapIso (arrowsIso G))

theorem objHomeo_drop (e : level s (nerve G) 1) :
    objHomeo G s (drop s (nerve G) 0 e) = (source G).pt (arrHomeo G s e) :=
  DFunLike.congr_fun (SFT.an_comm s (delta_source G)) e

theorem objHomeo_tip (e : level s (nerve G) 1) :
    objHomeo G s (tip s (nerve G) e) = (target G).pt (arrHomeo G s e) :=
  DFunLike.congr_fun (SFT.an_comm s (delta_target G)) e

theorem nerve_joint [UniversallyClosed (endpoints G).hom] :
    IsProperMap (fun e => (drop s (nerve G) 0 e, tip s (nerve G) e)) := by
  have hp := (isProperMap_endpoints G s).comp (arrHomeo G s).isProperMap
  have ho := (objHomeo G s).symm.isProperMap
  have e : (Prod.map (objHomeo G s).symm (objHomeo G s).symm) ∘
      ((fun r : (arrows G).pt s => ((source G).pt r, (target G).pt r)) ∘ arrHomeo G s) =
      (fun a => (drop s (nerve G) 0 a, tip s (nerve G) a)) := by
    funext a
    simp only [Function.comp_apply, Prod.map_apply, ← objHomeo_drop, ← objHomeo_tip,
      Homeomorph.symm_apply_apply]
  rw [← e]
  exact (ho.prodMap ho).comp hp

variable [Etale (source G).hom]

theorem nerve_faces : Faces (nerve G) where
  etale := by
    have : MorphismProperty.IsStableUnderComposition (@Etale.{0}) :=
      ⟨fun f g _ _ => Etale.etale_comp f g⟩
    exact first_face_property G (@Etale) (by intros; infer_instance) inferInstance
  cartesian := face_square G

variable [UniversallyClosed (endpoints G).hom]
    [WeaklyLocallyCompactSpace ((objects G).pt s)] [CompactSpace (Orbit G s)]

theorem nerve_normalized : ∃ c, Normalized s (nerve_faces G) c := by
  obtain ⟨K, hk, h⟩ := exists_compact_orbit_cover G s
  refine normalized_of_compact_cover _ _ (nerve_joint G s) _
    (hk.image (objHomeo G s).symm.continuous) ?_
  intro x
  obtain ⟨a, ha, hb⟩ := h (objHomeo G s x)
  refine ⟨(arrHomeo G s).symm a, (objHomeo G s).injective ?_,
    (target G).pt a, interior_subset hb, ?_⟩
  · rwa [objHomeo_drop, Homeomorph.apply_symm_apply]
  · apply (objHomeo G s).injective
    rw [Homeomorph.apply_symm_apply, objHomeo_tip, Homeomorph.apply_symm_apply]

theorem restriction_rows {X : SimplicialObject (SFT S)} {f : X ⟶ nerve G}
    (hf : IsCartesian f) : SimplicialCell.PositiveRows (diagram (SFT.anFunctor s)) (augment X) := by
  obtain ⟨_, hn⟩ := nerve_normalized G s
  exact positiveRows _ (hn.restrict hf)

/-- The rational cohomology of any cartesian restriction of the scheme
nerve, computed by invariant germs in degree zero of the nerve. -/
def restrictionEquiv {X : SimplicialObject (SFT S)} {f : X ⟶ nerve G}
    (hf : IsCartesian f) (a : ℤ) :
    (invariant s X).H a ≃ₗ[ℚ] SimplicialBetti.HB s ℚ X a :=
  compare _ _ (restriction_rows G s hf) a

end StackMHS.Betti.GermSum
