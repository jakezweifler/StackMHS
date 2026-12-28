import StackMHS.Duality.OrbitOverlapAffine

open StackMHS.Betti.GermSum.Slice

#check proper_of_fiber_equiv
#check fiber_ovSrc
#check fiber_ovTgt
#check degree_ovSrc
#check degree_ovTgt
#check proper_ovSrc
#check proper_ovTgt
#check finite_ovSrc
#check finite_ovTgt
#check exists_affine_overlap

#print axioms proper_of_fiber_equiv
#print axioms isOpen_overlap
#print axioms localHomeo_ovSrc
#print axioms localHomeo_ovTgt
#print axioms fiber_ovSrc
#print axioms fiber_ovTgt
#print axioms degree_ovSrc
#print axioms degree_ovTgt
#print axioms proper_ovSrc
#print axioms proper_ovTgt
#print axioms finite_ovSrc
#print axioms finite_ovTgt
#print axioms isFinite_endpoints
#print axioms exists_affine_overlap_range
#print axioms exists_affine_overlap

open AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice

-- On a single action chart the overlap is the whole restricted arrow space.
example {S : Scheme.{0}} (G : GroupoidScheme S)
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [Etale (source G).hom]
    [UniversallyClosed (endpoints G).hom] (b : S.pt ℂ)
    {x : space G b} (A : SchemeChart G b x) (u : A.domain) :
    IsProperMap (ovSrc G b A.domain A.domain) ∧
      Nat.card {r : overlap G b A.domain A.domain // ovSrc G b A.domain A.domain r = u} =
        Nat.card (Isotropy G b x) := by
  have st : Stable A A.domain := fun g y _ => (A.action g y).property
  exact ⟨proper_ovSrc A (Set.Subset.refl _) st A.isOpen A.isOpen rfl,
    degree_ovSrc A (Set.Subset.refl _) st rfl u⟩
