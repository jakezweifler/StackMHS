import StackMHS.Duality.RelativeReynolds

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open StackMHS StackMHS.Betti StackMHS.Betti.FiniteTransfer StackMHS.Descent.Groupoid
open StackMHS.Boundary
open scoped StackMHS.Boundary.NCAtlas

#check SimplicialPair.vertex_condition
#check SimplicialPair.vertex_lift
#check NCAtlas.chartRestriction
#check NCAtlas.chartRetraction
#check NCAtlas.chartReynolds_apply
#check NCAtlas.chartRestriction_range
#check NCAtlas.chartRestriction_isLimit

#print axioms Descent.CellHomotopy.cone
#print axioms Descent.SimplicialCell.faceHomotopy
#print axioms SimplicialPair.vertexFaceHomotopy
#print axioms SimplicialPair.vertex_condition
#print axioms SimplicialPair.vertex_projection
#print axioms SimplicialPair.connecting_vertex
#print axioms SimplicialPair.absoluteVertex_injective
#print axioms SimplicialPair.absProjector_lift
#print axioms SimplicialPair.absProjector_natural
#print axioms SimplicialPair.cartesian_left
#print axioms SimplicialPair.relTransfer_face
#print axioms SimplicialPair.relProjector_invariant
#print axioms SimplicialPair.relProjector_idempotent
#print axioms SimplicialPair.relProjector_projection
#print axioms SimplicialPair.delta_relProjector
#print axioms MHSCat.injective_of_projector
#print axioms MHSCat.lift_of_projector
#print axioms SimplicialPair.vertex_injective
#print axioms SimplicialPair.vertex_lift
#print axioms SimplicialPair.vertex_exact
#print axioms SimplicialPair.vertexIsLimit
#print axioms SimplicialPair.vertexRetraction_vertex
#print axioms SimplicialPair.vertex_vertexRetraction
#print axioms NCAtlas.chartSource_square
#print axioms NCAtlas.chartTarget_square
#print axioms NCAtlas.chartVertexIso
#print axioms NCAtlas.chartEdgeIso
#print axioms NCAtlas.chartEdgeIso_source
#print axioms NCAtlas.chartEdgeIso_target
#print axioms NCAtlas.chartRestriction_condition
#print axioms NCAtlas.chartReynolds_apply
#print axioms NCAtlas.compareOverlap_transfer
#print axioms NCAtlas.compareChart_reynolds
#print axioms NCAtlas.chartRestriction_retraction
#print axioms NCAtlas.chartRetraction_restriction
#print axioms NCAtlas.chartReynolds_idempotent
#print axioms NCAtlas.chartRestriction_injective
#print axioms NCAtlas.chartRestriction_range
#print axioms NCAtlas.chartTransfer_pull
#print axioms NCAtlas.chartRestriction_isLimit

noncomputable section

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [IsProper (source A.groupoid).hom] (s : K →+* ℂ) (i : ℤ)

/-- The chart splitting works even in the degree of the augmentation. -/
example : A.chartRestriction s 0 ≫ A.chartRetraction s 0 = 𝟙 _ :=
  A.chartRestriction_retraction s 0

/-- The exact pullback in cohomology of the relative nerve is split in MHS. -/
example : SplitMono (A.chartRestriction s i) :=
  ⟨A.chartRetraction s i, A.chartRestriction_retraction s i⟩

/-- Rational description using transfer and target pullback. -/
example (x : (relativeFunctor s i).obj (op (Arrow.mk A.chartInclusion))) :
    MHSCat.hom (A.chartRestriction s i) (MHSCat.hom (A.chartRetraction s i) x) =
      relativeH (Sp.pt s) A.chartSource_square i
        (pullPairH (Sp.pt s) A.chartTarget_square.w i x) :=
  (congrArg (fun f => MHSCat.hom f x) (A.chartRetraction_restriction s i)).trans
    (A.chartReynolds_apply s i x)
