import StackMHS.Hodge.FiniteTransferGroupoidProjector

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.GroupoidBetti

example {K : Type} [Field K] (s : K →+* ℂ) (G : GroupoidScheme (Sp K))
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsFinite (source G).hom] [Etale (source G).hom]
    (n : ℕ) (w : ℤ) :
    (StackMHS.MHSCat.weight w).map (objectRestriction s G n) ≫
      (StackMHS.MHSCat.weight w).map (objectRetraction s G n) = 𝟙 _ := by
  rw [← Functor.map_comp, objectRestriction_retraction, CategoryTheory.Functor.map_id]

#print axioms compareVertices_reynolds
#print axioms objectRestriction_retraction
#print axioms objectRetraction_restriction
#print axioms reynolds_idempotent
#print axioms objectSplitting
#print axioms reynolds_natural
#print axioms objectRetraction_natural
