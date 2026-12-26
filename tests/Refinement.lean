module

import StackMHS.Hodge.CommonRefinement

open CategoryTheory AlgebraicGeometry Opposite OAI.NumberTheory.Transcendence StackMHS
open StackMHS.Descent.Bisimplicial
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

namespace StackMHS.Betti

#check @rowDescentIso
#check @smoothRowsIso
#check @etaleRefinementIso
#check @refinementIso_natural
#print axioms bisimplicialMHS
#print axioms bisimplicialFunctor
#print axioms transposeIso
#print axioms transposeIso_natural
#print axioms transposeIso_twice
#print axioms rowComparison_natural
#print axioms rowComparison_isIso_iff
#print axioms rowDescentIso
#print axioms etaleRowsIso
#print axioms smoothRowsIso
#print axioms refinementMap_linear
#print axioms refinementIso
#print axioms refinementIso_symm
#print axioms refinementIso_natural
#print axioms etaleRefinementIso

set_option linter.concreteInstances false
variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
    (X Y : SimplicialObject (SimplicialObject.Augmented (SchFT K)))
    (e : (X ⋙ drop).flip ≅ Y ⋙ drop)
    (p q : ℕ → Arrow (SchFT K))
    [∀ n, Surjective (p n).hom.hom] [∀ n, Etale (p n).hom.hom]
    [∀ n, Surjective (q n).hom.hom] [∀ n, Etale (q n).hom.hom]

/-- Reversing the two presentations in H² undoes the comparison. -/
example (ep : ∀ n : ℕ, X _⦋n⦌ ≅ (p n).augmentedCechNerve)
    (eq : ∀ n : ℕ, Y _⦋n⦌ ≅ (q n).augmentedCechNerve) :
    (etaleRefinementIso s 2 X Y e p q ep eq).hom ≫
      (etaleRefinementIso s 2 Y X (reverse X Y e) q p eq ep).hom = 𝟙 _ :=
  (etaleRefinementIso s 2 X Y e p q ep eq).hom_inv_id

end StackMHS.Betti
