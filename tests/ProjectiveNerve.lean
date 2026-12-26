import StackMHS.Weights.ProjectiveNerve

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Groupoids StackMHS StackMHS.Betti StackMHS.Descent.Groupoid
open StackMHS.GroupoidBetti

noncomputable section

variable {K : Type} [Field K] (s : K →+* ℂ) (G : GroupoidScheme (Sp K))
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (n : ℕ)

-- Proper objects and finite source suffice. No smoothness of the arrows is needed.
example [IsProper (objects G).π] [IsFinite (source G).hom] :
    (MHSCat.grWeight n).obj (cohomology s n G) ≅ invariantGrade s G n n :=
  properTopIso s G n

-- Smooth projective objects suffice for the ungraded equalizer on the right.
example [Smooth (objects G).π] [IsProjective (objects G).π] [IsFinite (source G).hom] :
    (MHSCat.grWeight n).obj (cohomology s n G) ≅ invariantObject s G n := by
  have := IsProjective.isProper (objects G).π
  exact properPureIso s G n (scheme_pure s n (objects G))

#check @level_proper
#check @objectRestriction_natural
#check @properTopIso
#check @properPureIso
#check @objectRestriction_ker
#check @objectRestriction_exact
#print axioms level_proper
#print axioms grWeight_objectRestriction
#print axioms objectRestriction_natural
#print axioms GroupoidBetti.proper_upper
#print axioms properTopIso
#print axioms properTopIso_ι
#print axioms objectRestriction_top_mono
#print axioms properPureIso
#print axioms properPureIso_ι
#print axioms objectRestriction_ker
#print axioms objectRestriction_exact
