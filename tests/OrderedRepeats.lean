module

import StackMHS.Boundary.OrderedRepeats

open CategoryTheory AlgebraicGeometry StackMHS.Boundary.Ordered

#check repeatOpen_leg
#check repeatOpen_swap
#check includeComponents_select
#check includeComponents_transport
#check mk_mem_range_includeComponents
#check includeComponents_injective
#check exists_swap_of_not_distinct
#check mem_range_baseChange

#print axioms repeatOpen_leg
#print axioms repeatOpen_swap
#print axioms includeComponents_select
#print axioms includeComponents_transport
#print axioms mk_mem_range_includeComponents
#print axioms includeComponents_injective
#print axioms exists_swap_of_not_distinct
#print axioms mem_range_baseChange

/-- The component comparison includes the augmented term and the vertex level. -/
example {B X : Scheme} (ν : B ⟶ X) [IsSeparated ν] [Unramified ν]
    (n : ℕ) [Subsingleton (Fin n)] : Function.Bijective (includeComponents ν n) := by
  refine ⟨includeComponents_injective ν n, fun c => ?_⟩
  by_contra h
  obtain ⟨i, j, hij, _⟩ := exists_swap_of_not_distinct ν n c h
  exact hij (Subsingleton.elim i j)
