module

import StackMHS.Boundary.AtlasPresentation

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary
open StackMHS.Boundary.NCAtlas
open scoped StackMHS.Descent.Groupoid

#check presentationPair
#check restrictedZeroIso
#check existsUnique_closedIso
#check closedIso_imm
#check presentationPairIso

#print axioms StackMHS.Descent.RelativeVertices.Lifts.existsUnique_iso
#print axioms StackMHS.Boundary.NCAtlas.presentationPair
#print axioms StackMHS.Boundary.NCAtlas.restrictedVertices_imm
#print axioms StackMHS.Boundary.NCAtlas.existsUnique_closedIso
#print axioms StackMHS.Boundary.NCAtlas.closedIso_imm
#print axioms StackMHS.Boundary.NCAtlas.presentationPairIso

variable {K : Type} [Field K] (A : NCAtlas (Sp K)) [IsSFT A.groupoid.objects.hom]
    [IsSFT A.groupoid.arrows.hom]

-- The right side of the comparison is literally the identity of the ambient nerve.
example : A.presentationPairIso.hom.right = 𝟙 A.ambient := rfl

-- The relative morphism really is the inclusion induced from the full subgroupoid.
example : (Presentation.Pair.nerves (Sp K)).obj A.presentationPair =
    Arrow.mk (Descent.Groupoid.nerveMap A.restriction.hom) := rfl

example (e : Descent.Groupoid.nerve A.restriction.groupoid ≅ A.closed)
    (h : e.hom ≫ A.immersion = A.restrictedImmersion) : e = A.closedIso :=
  A.existsUnique_closedIso.unique h A.closedIso_imm
