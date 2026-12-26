module

import StackMHS.Hodge.GroupoidTop
import StackMHS.Hodge.GroupoidWeights

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Stacks.Groupoids
open StackMHS StackMHS.GroupoidBetti StackMHS.Descent.Groupoid

#check @structureOnNerve
#check @zeroEquiv
#check @pull_comp
#check @weightZero
#check @topIso
#check @isIso_iff_rows_quasiIso

#print axioms structureOnNerve
#print axioms weights
#print axioms degreeZero
#print axioms zeroEquiv
#print axioms zeroEquiv_structure
#print axioms StackMHS.GroupoidBetti.zeroIso
#print axioms pull_id
#print axioms pull_comp
#print axioms topIso
#print axioms topIso_ι
#print axioms level_smooth
#print axioms level_quasiProjective
#print axioms level_projective
#print axioms weightZero
#print axioms weightZero_natural
#print axioms isIso_weightZero_iff
#print axioms components_of_descent
#print axioms isIso_iff_rows_quasiIso

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

-- Quasi-projectivity and smoothness are unnecessary at the high end.
example : Nonempty ((MHSCat.grWeight 3).obj (cohomology s 2 G) ≅ invariantGrade s G 2 3) :=
  ⟨topIso s G 2 3 (by decide)⟩

-- An étale groupoid with smooth objects and quasi-projective levels zero and one.
example [Smooth (objects G).π] [Etale (source G).hom]
    [IsQuasiProjective (objects G).π] [IsQuasiProjective (arrows G).π] :
    Nonempty ((components s G).homology 2 ≃ₗ[ℚ] (structureOnNerve s 2 G).W 0) :=
  ⟨weightZero s G 2⟩
