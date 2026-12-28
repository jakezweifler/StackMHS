module

import StackMHS.Boundary.AtlasStrataPresentation

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS StackMHS.Boundary StackMHS.Descent StackMHS.Descent.Groupoid
open scoped Simplicial StackMHS.Boundary.NCAtlas

noncomputable section

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

example (n : ℕ) : Etale (A.distinctPresentation n).groupoid.source.left := inferInstance
example (n : ℕ) : Etale (A.distinctPresentation n).groupoid.target.left := inferInstance

example : nerve (A.distinctPresentation 0).groupoid ≅ A.ambient :=
  A.distinctNerveIso 0 ≪≫ A.distinctZeroIso

example (i : Fin 3) :
    nerveMap (A.distinctReindex i.succAboveEmb) ≫ (A.distinctNerveIso 2).hom =
      (A.distinctNerveIso 3).hom ≫ A.distinctPull i.succAboveEmb :=
  A.distinctNerveIso_natural _

#check Cartesian.reconstruct
#check Cartesian.nerveIso
#check Cartesian.nerveIso_natural
#check NCAtlas.distinctPresentationCohomology
#check NCAtlas.distinctPresentationCohomology_natural
#print axioms RelativeVertices.LastPullback.exists_iso
#print axioms Cartesian.lift
#print axioms Cartesian.groupoid
#print axioms Cartesian.reconstruct
#print axioms Cartesian.nerveIso_hom
#print axioms Cartesian.nerveIso_zero
#print axioms Cartesian.nerveIso_one
#print axioms Cartesian.nerveIso_natural
#print axioms NCAtlas.distinctPresentation
#print axioms NCAtlas.distinctProjection_source
#print axioms NCAtlas.distinctProjection_target
#print axioms NCAtlas.distinctSource
#print axioms NCAtlas.distinctTarget
#print axioms NCAtlas.smooth_distinct_objects
#print axioms NCAtlas.finite_distinct_projection
#print axioms NCAtlas.unramified_distinct_projection
#print axioms NCAtlas.distinctReindex_refl
#print axioms NCAtlas.distinctReindex_trans
#print axioms NCAtlas.distinctNerveIso
#print axioms NCAtlas.distinctNerveIso_projection
#print axioms NCAtlas.distinctNerveIso_natural
#print axioms NCAtlas.distinctPresentationCohomology_natural
