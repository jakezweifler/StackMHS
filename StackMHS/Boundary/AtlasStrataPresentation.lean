module

public import StackMHS.Boundary.AtlasStrata
public import StackMHS.Boundary.AtlasStrataMap
public import StackMHS.Geometry.Presentation

/-!
# Étale presentations of ordered branch strata

The objects and arrows are the actual ordered distinct loci in degrees
zero and one of the atlas. Restriction along any injection of indices
gives a homomorphism of the presenting groupoids. The nerve comparison
identifies the corresponding mixed Hodge structures and their pullbacks.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids
open scoped Simplicial
open StackMHS.Descent.Groupoid StackMHS.Betti

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {l m n : ℕ}

/-- Presentation of the stratum of n ordered distinct local branches. -/
def distinctPresentation (n : ℕ) : Presentation (Sp K) :=
  Presentation.of (Cartesian.reconstruct (A.distinctToAmbient n) (A.distinct_cartesian n))

/-- The map of the stratum to the ambient presentation. -/
def distinctProjection (n : ℕ) :
    GroupoidScheme.Hom (A.distinctPresentation n).groupoid A.groupoid :=
  Cartesian.toBase (A.distinctToAmbient n) (A.distinct_cartesian n)

theorem distinctProjection_source (n : ℕ) :
    IsPullback (mapOver (A.distinctProjection n).mapArrows)
      (source (A.distinctPresentation n).groupoid) (source A.groupoid)
      (mapOver (A.distinctProjection n).mapObjects) :=
  Cartesian.sourceSquare (A.distinctToAmbient n) (A.distinct_cartesian n)

theorem distinctProjection_target (n : ℕ) :
    IsPullback (mapOver (A.distinctProjection n).mapArrows)
      (target (A.distinctPresentation n).groupoid) (target A.groupoid)
      (mapOver (A.distinctProjection n).mapObjects) :=
  Cartesian.targetSquare (A.distinctToAmbient n) (A.distinct_cartesian n)

scoped instance distinctSource (n : ℕ) :
    Etale (A.distinctPresentation n).groupoid.source.left :=
  A.etale_distinct n (SimplexCategory.δ (0 : Fin 2)).op

scoped instance distinctTarget (n : ℕ) :
    Etale (A.distinctPresentation n).groupoid.target.left :=
  A.etale_distinct n (SimplexCategory.δ (1 : Fin 2)).op

theorem smooth_distinct_objects [PerfectField K] [Smooth A.groupoid.objects.hom] (n : ℕ) :
    Smooth (A.distinctPresentation n).groupoid.objects.hom :=
  A.smooth_distinct n (op ⦋0⦌)

theorem finite_distinct_projection (n : ℕ) :
    IsFinite (A.distinctProjection n).mapObjects.left := by
  change IsFinite (((A.distinctToAmbient n).app (op ⦋0⦌)).hom ≫ (objectsIso A.groupoid).hom.hom)
  have := A.finite_distinct n (op ⦋0⦌)
  infer_instance

theorem unramified_distinct_projection (n : ℕ) :
    Unramified (A.distinctProjection n).mapObjects.left := by
  change Unramified
    (((A.distinctToAmbient n).app (op ⦋0⦌)).hom ≫ (objectsIso A.groupoid).hom.hom)
  have := A.unramified_distinct n (op ⦋0⦌)
  exact MorphismProperty.comp_mem (@Unramified.{0}) _ _ inferInstance inferInstance

/-- Reindexing of ordered strata, including the face and permutation operations. -/
def distinctReindex (ι : Fin m ↪ Fin n) :
    GroupoidScheme.Hom (A.distinctPresentation n).groupoid (A.distinctPresentation m).groupoid :=
  Cartesian.reconstructMap (A.distinctToAmbient n) (A.distinct_cartesian n)
    (A.distinctToAmbient m) (A.distinct_cartesian m) (A.distinctPull ι)

theorem distinctReindex_refl (n : ℕ) :
    A.distinctReindex (Function.Embedding.refl (Fin n)) =
      AlgebraicGeometry.GroupoidScheme.Hom.id (A.distinctPresentation n).groupoid := by
  unfold distinctReindex
  rw [distinctPull_refl]
  exact CartesianOver.groupoidHom_ext _ _ (Over.OverMorphism.ext rfl) (Over.OverMorphism.ext rfl)

theorem distinctReindex_trans (ι : Fin l ↪ Fin m) (κ : Fin m ↪ Fin n) :
    A.distinctReindex (ι.trans κ) = AlgebraicGeometry.GroupoidScheme.Hom.comp
      (A.distinctReindex κ) (A.distinctReindex ι) := by
  unfold distinctReindex
  rw [← distinctPull_trans]
  exact CartesianOver.groupoidHom_ext _ _ (Over.OverMorphism.ext rfl) (Over.OverMorphism.ext rfl)

/-- Comparison of the geometric stratum with the simplicial scheme used in the resolution. -/
def distinctNerveIso (n : ℕ) :
    nerve (A.distinctPresentation n).groupoid ≅ A.distinctLevel n :=
  Cartesian.nerveIso (A.distinctToAmbient n) (A.distinct_cartesian n)

@[reassoc] theorem distinctNerveIso_projection (n : ℕ) :
    (A.distinctNerveIso n).hom ≫ A.distinctToAmbient n = nerveMap (A.distinctProjection n) :=
  Cartesian.nerveIso_hom (A.distinctToAmbient n) (A.distinct_cartesian n)

@[reassoc] theorem distinctNerveIso_natural (ι : Fin m ↪ Fin n) :
    nerveMap (A.distinctReindex ι) ≫ (A.distinctNerveIso m).hom =
      (A.distinctNerveIso n).hom ≫ A.distinctPull ι :=
  Cartesian.nerveIso_natural (A.distinctToAmbient n) (A.distinct_cartesian n)
    (A.distinctToAmbient m) (A.distinct_cartesian m) (A.distinctPull ι)

variable (s : K →+* ℂ) (q : ℤ)

/-- Cohomology of the presentation identifies with the corresponding
term of the actual ordered resolution, before taking signs. -/
def distinctPresentationCohomology (n : ℕ) :
    GroupoidBetti.cohomology s q (A.distinctPresentation n).groupoid ≅
      (A.distinctRow s q).obj n :=
  (simplicialFunctor s q).mapIso (A.distinctNerveIso n).symm.op

@[reassoc] theorem distinctPresentationCohomology_natural (ι : Fin m ↪ Fin n) :
    GroupoidBetti.pull s q (A.distinctReindex ι) ≫
        (A.distinctPresentationCohomology s q n).hom =
      (A.distinctPresentationCohomology s q m).hom ≫
        MHSCat.ofHom ((A.distinctRow s q).map ι) := by
  have e : (A.distinctNerveIso n).inv ≫ nerveMap (A.distinctReindex ι) =
      A.distinctPull ι ≫ (A.distinctNerveIso m).inv := by
    rw [← cancel_mono (A.distinctNerveIso m).hom, Category.assoc, distinctNerveIso_natural,
      Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have h := congrArg (fun f => (simplicialFunctor s q).map (Quiver.Hom.op f)) e
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
  exact h

end StackMHS.Boundary.NCAtlas
