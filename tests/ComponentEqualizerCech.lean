import StackMHS.Hodge.ComponentEqualizerCech

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Betti.ComponentEqualizer
open scoped Simplicial

#check base
#check base_injective
#check base_exact

#print axioms StackMHS.Weights.CechPower.face_square
#print axioms StackMHS.Weights.CechPower.endpoint_square
#print axioms StackMHS.Betti.ComponentEqualizer.descend
#print axioms StackMHS.Betti.ComponentEqualizer.descend_simplicial
#print axioms StackMHS.Betti.ComponentEqualizer.base_injective
#print axioms StackMHS.Betti.ComponentEqualizer.base_exact

-- Exactness at the Čech vertex using the two finite surjection assumptions alone.
example (p : SimplicialObject (Arrow (SchFT ℂ))) [∀ i : ℕ, IsFinite (p _⦋i⦌).hom.hom]
    [∀ i : ℕ, Surjective (p _⦋i⦌).hom.hom] :
    LinearMap.range (functor.map (base p).op).hom =
      LinearMap.ker ((cochains (resolution p)).d 0 1).hom :=
  (base_exact p).linearMap_ker_eq.symm
