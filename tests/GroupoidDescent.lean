import StackMHS.Descent.GroupoidRestriction

open CategoryTheory Opposite AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.GroupoidScheme
open StackMHS.Descent
open StackMHS.Descent.Groupoid
open scoped Simplicial

#check @RelativeVertices.Lifts.homotopic
#check @RelativeCech.bijective_of_comparison
#check @RelativeVertices.Lifts.bijective_of_smooth
#check @lifts_nerveMap
#check @bijective_nerveMap
#check @bijective_restriction

#print axioms RelativeVertices.Lifts.ext
#print axioms RelativeVertices.Lifts.homotopic
#print axioms RelativeCech.lifts_toBase
#print axioms RelativeCech.projection_diag_homotopic
#print axioms Bisimplicial.map_eq_rowMap
#print axioms Bisimplicial.bijective_map_of_rows
#print axioms Bisimplicial.bijective_pullS_of_rows
#print axioms Bisimplicial.bijective_pullS_of_columns
#print axioms RelativeCech.bijective_diag
#print axioms RelativeCech.bijective_diagonal
#print axioms RelativeCech.bijective_of_comparison
#print axioms RelativeVertices.Lifts.property
#print axioms RelativeVertices.Lifts.smooth
#print axioms RelativeVertices.Lifts.surjective
#print axioms RelativeVertices.Lifts.etale
#print axioms RelativeVertices.Lifts.bijective_of_smooth
#print axioms StackMHS.Descent.Groupoid.lift_functor
#print axioms pointEquiv_vertex
#print axioms lifts_mapDiagram
#print axioms lifts_diagramMap
#print axioms lifts_nerveMap
#print axioms nerveMap_smooth
#print axioms nerveMap_surjective
#print axioms nerveMap_etale
#print axioms bijective_nerveMap
#print axioms restrictionObjectsSFT
#print axioms restrictionArrowsSFT
#print axioms restrictionFullyFaithful
#print axioms restriction_smooth
#print axioms restriction_surjective
#print axioms bijective_restriction

variable {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- Étale atlas refinement via the displayed Stacks arrows, over integral
coefficients and in every degree. -/
example {U : Over S} [IsSFT U.hom] (g : U ⟶ G.objects)
    [Etale g.left] [Surjective g.left] (s : S.pt ℂ) (a : ℤ) :
    Function.Bijective (SimplicialBetti.pullB s ℤ a
      (StackMHS.Descent.Groupoid.nerveMap (restrict G g).hom)) :=
  bijective_restriction G g s ℤ a

/-- If the source of G is smooth we may use the arrow scheme as the atlas. -/
example [Smooth G.source.left] (s : S.pt ℂ) :
    Function.Bijective (SimplicialBetti.pullB s ℚ 2
      (StackMHS.Descent.Groupoid.nerveMap (restrict G G.source).hom)) := by
  have : Surjective G.source.left := by
    have hs : G.identity.left ≫ G.source.left = 𝟙 _ :=
      congrArg (fun f => f.left) G.source_identity
    have : Surjective (G.identity.left ≫ G.source.left) := by rw [hs]; infer_instance
    exact Surjective.of_comp G.identity.left G.source.left
  exact bijective_restriction G G.source s ℚ 2
