module

import StackMHS.Hodge.Augmented

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence StackMHS
open StackMHS.Descent.SimplicialBetti

namespace StackMHS.Betti

#check @augmentationMap_isIso_iff
#check @splitDescentIso
#check @refinement_isIso
#print axioms simplicialPull_homotopy
#print axioms augmentationMap
#print axioms augmentationMap_comp_single
#print axioms augmentationMap_natural
#print axioms augmentationMap_isIso_iff
#print axioms descentIso
#print axioms splitDescentIso
#print axioms splitDescentIso_natural
#print axioms splitDescentIso_eq
#print axioms refinement_isIso

set_option linter.concreteInstances false

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
    (X : SimplicialObject.Augmented (SchFT K))

/-- The two-sided inverse can use a different contraction from the forward construction. -/
example (e e' : SimplicialObject.Augmented.ExtraDegeneracy X) :
    (splitDescentIso s 2 X e).hom ≫ (splitDescentIso s 2 X e').inv = 𝟙 _ := by
  rw [splitDescentIso_eq s 2 X e e', Iso.hom_inv_id]

example {X Y : SimplicialObject.Augmented (SchFT K)} (f : X ⟶ Y) [IsIso f.right]
    (eX : SimplicialObject.Augmented.ExtraDegeneracy X)
    (eY : SimplicialObject.Augmented.ExtraDegeneracy Y) :
    Function.Bijective (pullB (Sp.pt s) ℚ 3 f.left) :=
  (simplicial_isIso_iff s 3 f.left).mp (refinement_isIso s 3 f
    (splitEquivS (SFT.anFunctor (Sp.pt s)) ℚ 3 X eX).bijective
    (splitEquivS (SFT.anFunctor (Sp.pt s)) ℚ 3 Y eY).bijective)

end StackMHS.Betti
