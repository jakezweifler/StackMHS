module

import StackMHS.Hodge.ExactAt
import StackMHS.Hodge.Tate

open StackMHS

#check @MHS.Hom.grWeight_exact
#check @MHS.Hom.hodge_exact
#check @MHS.Hom.weightHodge_exact
#check @MHSCat.consecutive_exact
#print axioms MHS.Hom.grWeight_exact
#print axioms MHS.Hom.hodge_exact
#print axioms MHS.Hom.weightHodge_exact
#print axioms MHSCat.consecutive_exact

/-- A noninjective map followed by a nonsurjective map, exact in the middle. -/
example (n p : ℤ) :
    let f := MHS.tateMap 0 ((LinearMap.inr ℚ ℚ ℚ).comp (LinearMap.snd ℚ ℚ ℚ))
    let g := MHS.tateMap 0 ((LinearMap.inl ℚ ℚ ℚ).comp (LinearMap.fst ℚ ℚ ℚ))
    Function.Exact (f.weightHodgeMap n p) (g.weightHodgeMap n p) := by
  intro f g
  apply MHS.Hom.weightHodge_exact
  rintro ⟨a,b⟩
  change (a, (0 : ℚ)) = (0 : ℚ × ℚ) ↔ ∃ x : ℚ × ℚ, ((0 : ℚ), x.2) = (a,b)
  constructor
  · intro h
    exact ⟨(0,b), Prod.ext (congrArg Prod.fst h).symm rfl⟩
  · rintro ⟨x,h⟩
    exact Prod.ext (congrArg Prod.fst h).symm rfl
