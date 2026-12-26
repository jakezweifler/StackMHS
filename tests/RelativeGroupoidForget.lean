module

import StackMHS.Boundary.RelativeGroupoidForget

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS StackMHS.Betti StackMHS.FiniteAction StackMHS.GroupoidBetti

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
  (i : ℤ) {U : SchFT K} [Nonempty (Compactification U)] (a : G →* End U)
  {A B : Compactification U} (r : A.Action a) (t : B.Action a)

/-- Restriction after projection from the relative nerve does not require
a map between the two equivariant compactifications. -/
theorem forget_compact_two_models :
    toAmbient s i a r ≫ pull s i
        (FiniteAction.hom a r.ambient (MonoidHom.id G) A.j (fun g => (r.comm g).symm)) =
    toAmbient s i a t ≫ pull s i
        (FiniteAction.hom a t.ambient (MonoidHom.id G) B.j (fun g => (t.comm g).symm)) :=
  (forgetCompact_eq s i a r).trans (forgetCompact_eq s i a t).symm

#print axioms SimplicialPair.comparison_projection
#print axioms SimplicialPair.comparison_connecting
#print axioms ActionNerve.projection_restriction
#print axioms ActionNerve.connecting_restriction
#print axioms FiniteAction.restriction_mono
#print axioms FiniteAction.restriction_naturality
#print axioms FiniteAction.projection_restriction
#print axioms FiniteAction.connecting_restriction
#print axioms FiniteAction.supportRestriction_mono
#print axioms FiniteAction.restriction_model
#print axioms FiniteAction.toAmbient_restriction
#print axioms FiniteAction.fromBoundary_restriction
#print axioms FiniteAction.forgetCompact_eq
#print axioms forget_compact_two_models
