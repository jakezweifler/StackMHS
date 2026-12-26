module

import StackMHS.Hodge.ChangeGroup

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.FiniteAction

#check @changeGroup
#check @changeGroupSplit
#check @changeGroup_isIso
#print axioms average_linear
#print axioms stackRestriction_range
#print axioms stackAverage_restriction
#print axioms stackRestriction_average
#print axioms changeGroup_restriction
#print axioms changeGroupSplit
#print axioms changeGroup_isIso
#print axioms changeGroup_id
#print axioms changeGroup_comp

universe w
variable {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ)) {X : SchFT ℂ} (hX : B.Contains X.X)

/-- Adding a kernel acting trivially has no effect on rational cohomology. -/
example {G J : Type} [Group G] [Finite G] [Group J] [Finite J] (b : J →* End X) (i : ℤ) :
    IsIso (changeGroup.{w} (RingHom.id ℂ) i hS hX b (MonoidHom.fst J G)) :=
  changeGroup_isIso.{w} (RingHom.id ℂ) i hS hX b (MonoidHom.fst J G) (fun j => ⟨(j,1), rfl⟩)
