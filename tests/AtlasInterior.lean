module

import StackMHS.Boundary.AtlasInterior

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary
open StackMHS.Boundary.NCAtlas
open scoped Simplicial StackMHS.Descent.Groupoid

#check interior
#check interior_etale
#check interior_smooth
#check interior_truePair
#check interior_cartesian
#check interiorNerveIso

#print axioms StackMHS.Boundary.NCAtlas.interior_invariant
#print axioms StackMHS.Boundary.NCAtlas.interior_source_square
#print axioms StackMHS.Boundary.NCAtlas.interior_etale
#print axioms StackMHS.Boundary.NCAtlas.interior_smooth
#print axioms StackMHS.Boundary.NCAtlas.interior_truePair
#print axioms StackMHS.Boundary.NCAtlas.interior_range
#print axioms StackMHS.Boundary.NCAtlas.interior_cartesian
#print axioms StackMHS.Boundary.NCAtlas.interiorNerve_smooth
#print axioms StackMHS.Boundary.NCAtlas.existsUnique_interiorNerveIso
#print axioms StackMHS.Boundary.NCAtlas.interiorNerveIso_imm

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

example : IsSFT A.interior.groupoid.objects.hom := inferInstance
example : IsSFT A.interior.groupoid.arrows.hom := inferInstance
example : Etale A.interior.groupoid.source.left := inferInstance
example [Smooth A.groupoid.objects.hom] : Smooth A.interior.groupoid.objects.hom := inferInstance

example (n : ℕ) : SFT.TruePair (A.immersion.app (.op ⦋n⦌)) (A.interiorImmersion.app (.op ⦋n⦌)) :=
  A.interior_truePair n

example (e : A.interiorNerve ≅ A.levelwiseInterior)
    (h : e.hom ≫ A.levelwiseImmersion = A.interiorImmersion) : e = A.interiorNerveIso :=
  A.existsUnique_interiorNerveIso.unique h A.interiorNerveIso_imm
