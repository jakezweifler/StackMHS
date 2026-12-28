import StackMHS.Betti.DenseComponents

open AlgebraicGeometry StackMHS.Betti StackMHS.Weights.SimplicialTower

#check dense_open_connected_basis
#check pathComponent_preimage_of_dense
#check componentMap_bijective_of_dense

#print axioms StackMHS.Betti.isConnected_inter_of_basis
#print axioms StackMHS.Betti.isConnected_inter_of_analytic
#print axioms StackMHS.Betti.locallyPathConnected_smooth
#print axioms StackMHS.Betti.dense_open_connected_basis
#print axioms StackMHS.Betti.dense_open_analytic
#print axioms StackMHS.Betti.pathComponent_preimage_of_dense
#print axioms StackMHS.Betti.componentMap_bijective_of_dense

-- Restriction of rational-valued functions on components, over the complex numbers.
example {U X : SchFT ℂ} (j : U ⟶ X) [IsOpenImmersion j.hom] [Smooth X.π]
    (hd : DenseRange j.hom) :
    Function.Bijective (LinearMap.funLeft ℚ ℚ (componentMap (Sp.pt (RingHom.id ℂ)) j)) := by
  let e := Equiv.ofBijective _ (componentMap_bijective_of_dense (RingHom.id ℂ) j hd)
  exact (Equiv.arrowCongr e.symm (Equiv.refl ℚ)).bijective
