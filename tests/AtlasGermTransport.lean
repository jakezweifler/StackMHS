module

import StackMHS.Boundary.AtlasGermTransport

open CategoryTheory AlgebraicGeometry
open StackMHS.Boundary StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice
open StackMHS.Descent.Groupoid

#print axioms levelOrdinaryEquiv
#print axioms levelSupportedEquiv
#print axioms levelEquiv_cup
#print axioms preimage_range_of_cartesian
#print axioms NCAtlas.germOpen_compl
#print axioms NCAtlas.isOpen_germOpen
#print axioms NCAtlas.preimage_germOpen
#print axioms NCAtlas.saturated_germOpen
#print axioms NCAtlas.objOrdinaryEquiv
#print axioms NCAtlas.objSupportedEquiv
#print axioms NCAtlas.objEquiv_cup

#check @NCAtlas.saturated_germOpen
#check @NCAtlas.objOrdinaryEquiv
#check @NCAtlas.objSupportedEquiv
#check @NCAtlas.objEquiv_cup

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

example (r : relations A.groupoid b) :
    tgt A.groupoid b r ∈ A.germOpen ↔ src A.groupoid b r ∈ A.germOpen :=
  A.saturated_germOpen r

variable [UniversallyClosed (endpoints A.groupoid).hom] [CompactSpace (Orbit A.groupoid b)]

example (x : (Sections.ordinary (src A.groupoid b) (tgt A.groupoid b) A.germOpen).H 1)
    (y : (Sections.compacts (src A.groupoid b) (tgt A.groupoid b) A.germOpen).H 1) :
    A.germCup (show (1 : ℤ) + 1 = 2 by decide) (A.objOrdinaryEquiv 1 x) (A.objSupportedEquiv 1 y) =
      A.objSupportedEquiv 2 ((Sections.cup (src A.groupoid b) (tgt A.groupoid b) A.germOpen).H
        (by decide : (1 : ℤ) + 1 = 2) x y) :=
  A.objEquiv_cup (by decide : (1 : ℤ) + 1 = 2) x y
