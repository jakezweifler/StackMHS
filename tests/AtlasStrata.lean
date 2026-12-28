module

import StackMHS.Boundary.AtlasStrata

open AlgebraicGeometry CategoryTheory Opposite StackMHS StackMHS.Boundary NCAtlas
open scoped Simplicial

#check distinctZeroIso
#check distinctToAmbient
#check distinctPull_toAmbient
#check distinctIncl_cartesian
#check distinct_cartesian
#check finite_distinct
#check unramified_distinct
#check etale_distinct
#check distinct_faces
#check smooth_distinct_succ
#check smooth_distinct
#check distinct_vanish

#print axioms distinctZeroIso
#print axioms distinctPull_toAmbient
#print axioms distinctIncl_cartesian
#print axioms distinct_cartesian
#print axioms finite_distinct
#print axioms unramified_distinct
#print axioms etale_distinct
#print axioms distinct_faces
#print axioms smooth_distinct_succ
#print axioms smooth_distinct
#print axioms distinct_vanish

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

example : A.distinctZeroIso.hom = A.distinctToAmbient 0 := A.distinctToAmbient_zero.symm

example (n : ℕ) (i : SimplexCategoryᵒᵖ) : Smooth ((A.distinctLevel (n + 1)).obj i).π ∧
    IsFinite ((A.distinctToAmbient (n + 1)).app i).hom ∧
    Unramified ((A.distinctToAmbient (n + 1)).app i).hom :=
  ⟨A.smooth_distinct_succ n i, A.finite_distinct _ i, A.unramified_distinct _ i⟩

example [Smooth A.groupoid.objects.hom] (n q : ℕ) (hq : 0 < q) :
    ((A.distinctRow (RingHom.id ℂ) q).obj n).str.W 0 = ⊥ :=
  A.distinct_vanish (RingHom.id ℂ) n q hq
