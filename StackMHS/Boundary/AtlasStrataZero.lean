module

public import StackMHS.Boundary.AtlasStrataStack

/-!
# The empty ordered stratum is the ambient stack

The common-point projection is a strict isomorphism of presentations in
arity zero. Hence it identifies the quotient with the ambient stack.
Every reindexing to the empty tuple agrees over this isomorphism with
the common-point projection, including the augmentation in arity one.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid
open scoped Simplicial StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Boundary.NCAtlas

namespace EmptyTuple

variable {S : Scheme.{0}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)
  [IsIso f.mapObjects] [IsIso f.mapArrows]

/-- Invert a strict isomorphism of groupoids. -/
def inverse : GroupoidScheme.Hom H G where
  mapObjects := inv f.mapObjects
  mapArrows := inv f.mapArrows
  map_source := by
    rw [← cancel_mono f.mapObjects, Category.assoc, ← f.map_source, IsIso.inv_hom_id_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  map_target := by
    rw [← cancel_mono f.mapObjects, Category.assoc, ← f.map_target, IsIso.inv_hom_id_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  map_identity := by
    rw [← cancel_mono f.mapArrows, Category.assoc, ← f.map_identity, IsIso.inv_hom_id_assoc,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  map_comp T a b w w' := by
    rw [← cancel_mono f.mapArrows, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      f.map_comp T _ _ w' (by simpa using w)]
    apply congrArg (· ≫ H.comp)
    apply pullback.hom_ext <;> simp

theorem hom_inverse : AlgebraicGeometry.GroupoidScheme.Hom.comp f (inverse f) =
    AlgebraicGeometry.GroupoidScheme.Hom.id G :=
  CartesianOver.groupoidHom_ext _ _ (IsIso.hom_inv_id f.mapObjects)
    (IsIso.hom_inv_id f.mapArrows)

theorem inverse_hom : AlgebraicGeometry.GroupoidScheme.Hom.comp (inverse f) f =
    AlgebraicGeometry.GroupoidScheme.Hom.id H :=
  CartesianOver.groupoidHom_ext _ _ (IsIso.inv_hom_id f.mapObjects)
    (IsIso.inv_hom_id f.mapArrows)

end EmptyTuple

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {B : BigFppfSite.{0}} (s : K →+* ℂ) (q : ℤ) (hS : B.Contains (Sp K))
    {m n : ℕ}

scoped instance emptyObjects : IsIso (A.distinctProjection 0).mapObjects := by
  have : IsIso (A.distinctToAmbient 0) := by rw [distinctToAmbient_zero]; infer_instance
  have : IsIso ((Over.forget _).map (A.distinctProjection 0).mapObjects) :=
    inferInstanceAs (IsIso (((A.distinctToAmbient 0).app (op ⦋0⦌)).hom ≫
      (objectsIso A.groupoid).hom.hom))
  exact isIso_of_reflects_iso _ (Over.forget _)

scoped instance emptyArrows : IsIso (A.distinctProjection 0).mapArrows := by
  have : IsIso (A.distinctToAmbient 0) := by rw [distinctToAmbient_zero]; infer_instance
  have : IsIso ((Over.forget _).map (A.distinctProjection 0).mapArrows) :=
    inferInstanceAs (IsIso (((A.distinctToAmbient 0).app (op ⦋1⦌)).hom ≫
      (arrowsIso A.groupoid).hom.hom))
  exact isIso_of_reflects_iso _ (Over.forget _)

/-- Forgetting the empty tuple is an isomorphism of presentations. -/
def distinctPresentationZeroIso : A.distinctPresentation 0 ≅ Presentation.of A.groupoid where
  hom := A.distinctProjection 0
  inv := EmptyTuple.inverse (H := A.groupoid) (A.distinctProjection 0)
  hom_inv_id := EmptyTuple.hom_inverse (A.distinctProjection 0)
  inv_hom_id := EmptyTuple.inverse_hom (A.distinctProjection 0)

theorem distinctReindex_projection (ι : Fin m ↪ Fin n) :
    AlgebraicGeometry.GroupoidScheme.Hom.comp (A.distinctReindex ι) (A.distinctProjection m) =
      A.distinctProjection n := by
  apply CartesianOver.groupoidHom_ext
  · apply Over.OverMorphism.ext
    change ((A.distinctPull ι).app (op ⦋0⦌)).hom ≫
        ((A.distinctToAmbient m).app (op ⦋0⦌)).hom ≫ (objectsIso A.groupoid).hom.hom =
      ((A.distinctToAmbient n).app (op ⦋0⦌)).hom ≫ (objectsIso A.groupoid).hom.hom
    rw [← Category.assoc, ← SFT.comp_hom, ← NatTrans.comp_app, distinctPull_toAmbient]
  · apply Over.OverMorphism.ext
    change ((A.distinctPull ι).app (op ⦋1⦌)).hom ≫
        ((A.distinctToAmbient m).app (op ⦋1⦌)).hom ≫ (arrowsIso A.groupoid).hom.hom =
      ((A.distinctToAmbient n).app (op ⦋1⦌)).hom ≫ (arrowsIso A.groupoid).hom.hom
    rw [← Category.assoc, ← SFT.comp_hom, ← NatTrans.comp_app, distinctPull_toAmbient]

/-- The empty tuple over the ambient fppf quotient. -/
def distinctStackZeroIso : A.distinctStack.{w} hS 0 ≅ A.ambientStack.{w} hS where
  hom := A.distinctStackProjection hS 0
  inv := SFTStack.quotientMap.{w} hS
    (A.ambient_contains_objects hS) (A.ambient_contains_arrows hS)
    (A.distinct_contains_objects hS 0) (A.distinct_contains_arrows hS 0)
    (EmptyTuple.inverse (A.distinctProjection 0))
  hom_inv_id := by
    erw [distinctStackProjection, ← SFTStack.quotientMap_comp,
      EmptyTuple.hom_inverse, SFTStack.quotientMap_id]
    rfl
  inv_hom_id := by
    erw [distinctStackProjection, ← SFTStack.quotientMap_comp,
      EmptyTuple.inverse_hom, SFTStack.quotientMap_id]
    rfl

@[reassoc] theorem distinctStackMap_projection (ι : Fin m ↪ Fin n) :
    A.distinctStackMap.{w} hS ι ≫ A.distinctStackProjection.{w} hS m =
      A.distinctStackProjection.{w} hS n := by
  erw [distinctStackMap, distinctStackProjection, ← SFTStack.quotientMap_comp,
    distinctReindex_projection]
  rfl

/-- The reindexing that forgets all entries is the common-point projection. -/
@[reassoc] theorem distinctStack_augmentation (ι : Fin 0 ↪ Fin n) :
    A.distinctStackMap.{w} hS ι ≫ (A.distinctStackZeroIso.{w} hS).hom =
      A.distinctStackProjection.{w} hS n :=
  A.distinctStackMap_projection.{w} hS ι

/-- Pullback along the projection agrees with the actual simplicial
augmentation in mixed Hodge structures. -/
@[reassoc] theorem distinctStackCohomology_projection (n : ℕ) :
    (SFTStack.ordinary s q).map (A.distinctStackProjection.{w} hS n).op ≫
        (A.distinctStackCohomology.{w} s q hS n).hom =
      (A.ambientCohomology.{w} s q hS).hom ≫
        (simplicialFunctor s q).map (A.distinctToAmbient n).op := by
  have hz : (SFTStack.ordinary s q).map (A.distinctStackProjection.{w} hS n).op ≫
        (A.distinctQuotientCohomology.{w} s q hS n).hom =
      (A.ambientCohomology.{w} s q hS).hom ≫ GroupoidBetti.pull s q (A.distinctProjection n) :=
    SFTStack.quotientCohomology_natural.{w} s q hS
      (A.distinct_contains_objects hS n) (A.distinct_contains_arrows hS n)
      (A.ambient_contains_objects hS) (A.ambient_contains_arrows hS) (A.distinctProjection n)
  erw [distinctStackCohomology, Iso.trans_hom, ← Category.assoc, hz, Category.assoc]
  have e : (A.distinctNerveIso n).inv ≫ nerveMap (A.distinctProjection n) =
      A.distinctToAmbient n := by
    rw [← distinctNerveIso_projection, Iso.inv_hom_id_assoc]
  have t := congrArg (fun f => (simplicialFunctor s q).map (Quiver.Hom.op f)) e
  rw [op_comp, CategoryTheory.Functor.map_comp] at t
  exact congrArg ((A.ambientCohomology.{w} s q hS).hom ≫ ·) t

end StackMHS.Boundary.NCAtlas
