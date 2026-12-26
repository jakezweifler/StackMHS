module

import StackMHS.Boundary.RelativeGroupoid

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS StackMHS.Betti StackMHS.FiniteAction

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
  (i : ℤ) {U : SchFT K} [Nonempty (Compactification U)] (a : G →* End U)
  {A : Compactification U} (r : A.Action a)

/-- Taking any other groupoid pair related by a common refinement
gives the same compact-support model. -/
noncomputable def commonModel {P Q : Presentation.Pair (Sp K)}
    (u : Q ⟶ r.presentationPair) (v : Q ⟶ P)
    (hu : Presentation.Pair.changes _ u) (hv : Presentation.Pair.changes _ v) :
    Presentation.Pair.cohomology s i P ≅ compactlySupported s i a :=
  r.viaPresentationPair s i (Presentation.Pair.zigzag u v hu hv) ≪≫
    (invariantSupportIso s i a).symm

open Compactification.Action

#print axioms pairNerveIso
#print axioms presentationPairMap
#print axioms groupoidPairIso_naturality
#print axioms groupoidSupportIso_naturality
#print axioms groupoidFixedIso_naturality
#print axioms viaPresentationPair
#print axioms viaPresentationPair_trans
#print axioms viaPresentationPair_naturality
#print axioms FiniteAction.compactlySupportedIso
#print axioms FiniteAction.invariantSupportIso
#print axioms supportPull_invariants
#print axioms supportPull_normalized
#print axioms supportPull_model
#print axioms supportPull_realized
#print axioms forgetCompact_naturality
#print axioms forgetCompact_proper
#print axioms properIso
#print axioms commonModel
