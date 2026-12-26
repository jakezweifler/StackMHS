module

import StackMHS.Hodge.SimplicialPairDescent
import StackMHS.Hodge.ActionNatural

open CategoryTheory AlgebraicGeometry Opposite OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti StackMHS.ActionNerve StackMHS.Betti.SimplicialPair

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {X Y : SchFT K}
    (φ : H →* G) (u : X ⟶ Y)

/-- Dropping homogeneous coordinates at the two ends of an arbitrary
map, even for two different groups, gives back relative singular cohomology. -/
noncomputable def homogeneous_pair :
    MHSCat.of (relativeMHS s i u) ≅
      (cohomology s i).obj (op (Arrow.mk (homogeneousOfHom φ u))) :=
  splitIso s i (Arrow.mk (augmentedMap φ u)) (extra H X) (extra G Y)

#print axioms OrbitMap.arrow
#print axioms OrbitMap.trivial_descends
#print axioms Cone.descends
#print axioms Cone.isIso
#print axioms SimplicialPair.isIso
#print axioms SimplicialPair.descends
#print axioms SimplicialPair.inclusion_isIso
#print axioms SimplicialPair.stabilityIso
#print axioms SimplicialPair.singlePairIso
#print axioms SimplicialPair.comparison
#print axioms SimplicialPair.comparison_isIso
#print axioms SimplicialPair.splitIso
#print axioms SimplicialPair.splitIso_natural
#print axioms homogeneous_pair
