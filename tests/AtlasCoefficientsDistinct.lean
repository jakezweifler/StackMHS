module

import StackMHS.Boundary.AtlasCoefficientsDistinct

open AlgebraicGeometry CategoryTheory StackMHS StackMHS.Boundary NCAtlas
open scoped Function

#check arityIso
#check piece
#check piece_open
#check piece_closed
#check piece_disjoint
#check piece_cover
#check piece_swap
#check distinctLevel
#check distinctPull_incl
#check distinctIso
#check distinctIso_chart
#check distinctIso_pull
#check distinctRow
#check restrictRow
#check distinctRow_differential

#print axioms Ordered.diagonalSet_baseChange
#print axioms Ordered.pieceSet_baseChange
#print axioms Ordered.pieceSet_clopen
#print axioms Ordered.pieceSet_disjoint
#print axioms Ordered.exists_mem_pieceSet
#print axioms arityIso_chart
#print axioms arityIso_pull
#print axioms pieceOpen_chart
#print axioms piece_open
#print axioms piece_closed
#print axioms piece_disjoint
#print axioms piece_cover
#print axioms piece_swap
#print axioms distinctPull_incl
#print axioms distinctIso
#print axioms distinctIso_chart
#print axioms distinctIso_pull
#print axioms distinctRow
#print axioms restrictRow
#print axioms distinctRow_differential

variable {K : Type} [Field K] (A : NCAtlas (Sp K)) [IsSFT A.groupoid.objects.hom]
    [IsSFT A.groupoid.arrows.hom] (n : ℕ)

example (i : SimplexCategoryᵒᵖ) :
    IsOpenImmersion ((A.distinctIncl n).app i).hom ∧
    IsClosedImmersion ((A.distinctIncl n).app i).hom :=
  ⟨inferInstance, inferInstance⟩

example (s : K →+* ℂ) (q : ℤ) :
    (A.restrictRow s q).app n = Betti.simplicialPull s q (A.pieceIncl n none) := rfl

example (d : PairIndex n) :
    (Branches.permSign (Equiv.swap d.val.1 d.val.2) = -1) ∧
    A.pieceIncl n (some d) ≫ A.fullPull (Equiv.swap d.val.1 d.val.2).symm =
      A.pieceIncl n (some d) :=
  ⟨Branches.permSign_swap d.property, A.piece_swap n d⟩
