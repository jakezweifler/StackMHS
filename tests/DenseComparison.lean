import StackMHS.Betti.DenseComparison

open AlgebraicGeometry StackMHS.Betti StackMHS.Weights.SimplicialTower

#check projective_clopen
#check irreducible_joined
#check joined_iff_connectedComponent
#check complexComponents
#check complexComponents_naturality

#print axioms StackMHS.Betti.projective_clopen
#print axioms StackMHS.Betti.projective_joined
#print axioms StackMHS.Betti.smoothQP_joined
#print axioms StackMHS.Betti.irreducibleQP_joined
#print axioms StackMHS.Betti.exists_pt_locallyClosed
#print axioms StackMHS.Betti.irreducible_joined
#print axioms StackMHS.Betti.irreducible_closed_joined
#print axioms StackMHS.Betti.joined_of_connectedComponent
#print axioms StackMHS.Betti.joined_iff_connectedComponent
#print axioms StackMHS.Betti.complexComponents
#print axioms StackMHS.Betti.complexComponents_naturality

-- Rational pullback on components, for arbitrary SFT schemes over ℂ.
example {X Y : SchFT ℂ} (f : X ⟶ Y) (u : ConnectedComponents Y.X → ℚ) :
    LinearMap.funLeft ℚ ℚ (componentMap complexBasePoint f) (u ∘ complexComponents Y) =
      (LinearMap.funLeft ℚ ℚ f.hom.continuous.connectedComponentsMap u) ∘ complexComponents X := by
  funext a
  exact congrArg u (complexComponents_naturality f a)
