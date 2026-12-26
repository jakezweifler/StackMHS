import StackMHS.Weights.ProjectiveSimplicialPure

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open StackMHS StackMHS.Betti StackMHS.Weights.SimplicialTower
open scoped Simplicial

noncomputable section

variable {K : Type} [Field K] (s : K →+* ℂ) (Y : SimplicialObject (SchFT K))
    (n : ℕ) (h : ∀ p : ℕ, IsProper (Y _⦋p⦌).π)

-- Only the vertices have to be smooth projective.
include h in
example [Smooth (Y _⦋0⦌).π] [IsProjective (Y _⦋0⦌).π] :
    Function.Exact (MHSCat.hom (vertexRestriction s Y n)).toLinearMap
      ((schemePull s n (Y.δ (0 : Fin 2))).toLinearMap -
        (schemePull s n (Y.δ (1 : Fin 2))).toLinearMap) :=
  proper_vertex_exact s Y n h (scheme_pure s n _)

#check @proper_weight_bounds
#check @properTopGrWeightIso
#check @properMatchingIso_natural
#check @proper_vertex_kernel
#check @properPureMatchingIso
#check @proper_vertex_exact
#print axioms gradedEdge_exact_of_restrictions
#print axioms proper_piece_bounds
#print axioms proper_isIso_gradedRestriction
#print axioms proper_weight_bounds
#print axioms proper_upper
#print axioms proper_gradedEdge_exact
#print axioms properGradedEdgeIsLimit
#print axioms properTopGrWeightIso
#print axioms properTopGrWeightIso_hom_ι
#print axioms vertexRestriction_natural
#print axioms properMatchingIso
#print axioms properMatchingIso_ι
#print axioms mono_grade_vertexRestriction
#print axioms properMatchingIso_natural
#print axioms proper_vertex_kernel_of_mono
#print axioms proper_vertex_kernel
#print axioms MHSCat.eq_of_pure_source
#print axioms MHSCat.pureEqualizerIso
#print axioms MHSCat.pureEqualizerIso_ι
#print axioms MHSCat.projectTopWeight_factor
#print axioms MHSCat.exact_of_top_equalizer
#print axioms properPureMatchingIso
#print axioms properPureMatchingIso_ι
#print axioms proper_vertex_exact
