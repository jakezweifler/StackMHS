module

import StackMHS.Boundary.RelativeGroupoidLocalization

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS StackMHS.Betti StackMHS.FiniteAction

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
  (i : ℤ) {U : SchFT K} [Nonempty (Compactification U)] (a : G →* End U)
  {A : Compactification U} (r : A.Action a)

/-- The actual restriction on the boundary groupoid is exact at the
weight-zero piece of the ordinary ambient groupoid cohomology. -/
theorem groupoid_weight_zero :
    Function.Exact ((MHSCat.hom (toAmbient s i a r)).weightMap 0)
      ((MHSCat.hom (GroupoidBetti.pull s i
        (FiniteAction.hom r.boundary r.ambient (MonoidHom.id G)
          A.inclusion r.boundary_comm))).weightMap 0) :=
  ((compactificationLongExact s a r).weight 0).mid i

#print axioms SimplicialPair.connecting
#print axioms SimplicialPair.longExact
#print axioms Presentation.Pair.longExact
#print axioms Presentation.Pair.projection_naturality
#print axioms Presentation.Pair.connecting_naturality
#print axioms Presentation.Pair.projection_localized
#print axioms Presentation.Pair.connecting_localized
#print axioms Presentation.Pair.restriction_localized
#print axioms FiniteAction.supportPull_id
#print axioms FiniteAction.supportPull_comp
#print axioms FiniteAction.supportLocalization
#print axioms compactificationLongExact
#print axioms groupoid_weight_zero
