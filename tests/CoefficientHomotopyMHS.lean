module

import StackMHS.Boundary.CoefficientHomotopyMHS

open CategoryTheory StackMHS StackMHS.Boundary HodgeCoefficientDiagram

#check HodgeCoefficientDiagram.mk
#check rational
#check branchRow
#check rational_d
#check rational_average
#check rational_alternating
#check rational_operate
#check averageHomotopy
#check signedHomotopyEquiv
#check signedIso
#check quasiIso_inclusion

#print axioms rational_d
#print axioms rational_average
#print axioms rational_alternating
#print axioms rational_operate
#print axioms projector_faceSum
#print axioms inclusion_projection
#print axioms averageHomotopy
#print axioms signedHomotopyEquiv
#print axioms signedIso
#print axioms quasiIso_inclusion

universe u

variable (D : HodgeCoefficientDiagram.{u}) (n : ℕ)

/-- The comparison on cohomology is induced by inclusion of the actual sign substructures. -/
example : (D.signedIso n).hom = HomologicalComplex.homologyMap D.inclusion n := rfl

example : (D.signedIso n).inv = HomologicalComplex.homologyMap D.projection n := rfl

example : (D.projection ≫ D.inclusion).f n = MHSCat.ofHom (D.branchRow.projector n) :=
  D.branchRow.inclusion_projection n

example (x : D.obj n) : D.branchRow.faceSum n x =
    ∑ i : Fin (n + 1), Branches.faceSign i • D.map i.succAbove x :=
  D.branchRow.faceSum_apply x
