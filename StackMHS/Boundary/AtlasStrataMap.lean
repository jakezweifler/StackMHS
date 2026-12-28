module

public import StackMHS.Boundary.AtlasStrataNerve

/-!
# Functoriality of the reconstructed groupoids

A simplicial morphism acts on objects and arrows in dimensions zero and
one. Naturality for the outer two faces determines its action on pairs,
and naturality for the middle face gives compatibility with composition.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Stacks.Groupoids
open scoped Simplicial

namespace StackMHS.Descent.Groupoid.Cartesian

variable {S : Scheme.{0}} {G H : GroupoidScheme S}
  [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
  [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
  {Y X : SimplicialObject (SFT S)}
  (u : Y ⟶ nerve G)
  (hu : ∀ {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j),
    IsPullback (u.app i) (Y.map f) ((nerve G).map f) (u.app j))
  (v : X ⟶ nerve H)
  (hv : ∀ {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j),
    IsPullback (v.app i) (X.map f) ((nerve H).map f) (v.app j))
  (f : Y ⟶ X)

/-- The map of diagrams in the slice. -/
def sliceMap : inSlice Y ⟶ inSlice X where
  app i := Over.homMk (f.app i).hom (f.app i).over
  naturality _ _ g := Over.OverMorphism.ext (congrArg SFT.Hom.hom (f.naturality g))

abbrev pairs := pairSquare _ (overNerve u) (overNerve_cartesian u hu)

/-- The simplicial map on ordered pairs of arrows agrees with the map of pullbacks. -/
theorem pairs_map (T : Over S) (a b : T ⟶ (inSlice Y) _⦋1⦌)
    (w : a ≫ (inSlice Y).δ (0 : Fin 2) = b ≫ (inSlice Y).δ (1 : Fin 2))
    (w' : (a ≫ (sliceMap f).app (op ⦋1⦌)) ≫ (inSlice X).δ (0 : Fin 2) =
      (b ≫ (sliceMap f).app (op ⦋1⦌)) ≫ (inSlice X).δ (1 : Fin 2)) :
    (pullback.lift a b w ≫ (pairs u hu).isoPullback.inv) ≫ (sliceMap f).app (op ⦋2⦌) =
      pullback.lift _ _ w' ≫ (pairs v hv).isoPullback.inv := by
  apply (pairs v hv).hom_ext
  · simp only [Category.assoc, ← SimplicialObject.δ_naturality, IsPullback.isoPullback_inv_fst_assoc,
      pullback.lift_fst_assoc, IsPullback.isoPullback_inv_fst, pullback.lift_fst]
  · simp only [Category.assoc, ← SimplicialObject.δ_naturality, IsPullback.isoPullback_inv_snd_assoc,
      pullback.lift_snd_assoc, IsPullback.isoPullback_inv_snd, pullback.lift_snd]

/-- The induced map of actual groupoid schemes. -/
def reconstructMap : GroupoidScheme.Hom (reconstruct u hu) (reconstruct v hv) where
  mapObjects := (sliceMap f).app (op ⦋0⦌)
  mapArrows := (sliceMap f).app (op ⦋1⦌)
  map_source := (SimplicialObject.δ_naturality (sliceMap f) (0 : Fin 2)).symm
  map_target := (SimplicialObject.δ_naturality (sliceMap f) (1 : Fin 2)).symm
  map_identity := (SimplicialObject.σ_naturality (sliceMap f) (0 : Fin 1)).symm
  map_comp T a b w w' := by
    change (pullback.lift a b w ≫ (pairs u hu).isoPullback.inv ≫
        (inSlice Y).δ (1 : Fin 3)) ≫ (sliceMap f).app (op ⦋1⦌) =
      pullback.lift _ _ w' ≫ (pairs v hv).isoPullback.inv ≫ (inSlice X).δ (1 : Fin 3)
    erw [← Category.assoc, Category.assoc, SimplicialObject.δ_naturality,
      ← Category.assoc, pairs_map u hu v hv f T a b w w', Category.assoc]

@[reassoc]
theorem nerveIso_natural :
    nerveMap (reconstructMap u hu v hv f) ≫ (nerveIso v hv).hom =
      (nerveIso u hu).hom ≫ f := by
  rw [← cancel_mono (nerveIso v hv).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply map_ext
  · erw [← cancel_mono (objectsIso (reconstruct v hv)).hom, nerveMap_objects,
      ← nerveIso_zero v hv, NatTrans.comp_app, Category.assoc, ← NatTrans.comp_app,
      Iso.inv_hom_id, NatTrans.id_app, Category.comp_id, NatTrans.comp_app, nerveIso_zero]
    rfl
  · erw [← cancel_mono (arrowsIso (reconstruct v hv)).hom, nerveMap_arrows,
      ← nerveIso_one v hv, NatTrans.comp_app, Category.assoc, ← NatTrans.comp_app,
      Iso.inv_hom_id, NatTrans.id_app, Category.comp_id, NatTrans.comp_app, nerveIso_one]
    rfl

end StackMHS.Descent.Groupoid.Cartesian
