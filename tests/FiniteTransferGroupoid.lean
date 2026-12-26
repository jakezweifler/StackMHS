import StackMHS.Weights.FiniteTransferGroupoid

open AlgebraicGeometry CategoryTheory Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.GroupoidBetti

example {K : Type} [Field K] (s : K →+* ℂ) (G : GroupoidScheme (Sp K))
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsFinite (source G).hom] [Etale (source G).hom]
    [Smooth (objects G).π] [IsProjective (objects G).π] (n : ℕ) :
    (structureOnNerve s n G).IsPure n :=
  finiteEtale_smooth_projective s G n

#print axioms compareSingularFaces
#print axioms finiteEtaleIso
#print axioms finiteEtaleIso_ι
#print axioms finiteEtale_mono
#print axioms finiteEtale_pure
#print axioms finiteEtale_smooth_projective
#print axioms finiteEtalePull_ι
#print axioms finiteEtaleIso_natural
