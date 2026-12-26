import StackMHS.Betti.FiniteTransfer

open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Betti.FiniteCover

example (X : Type) [TopologicalSpace X] [T2Space X] (i : ℤ) :
    transferH (p := ContinuousMap.id X)
      (.of_proper isProperMap_id (Homeomorph.refl X).isLocalHomeomorph) i = LinearMap.id := by
  ext x
  simpa using transferH_pullH (p := ContinuousMap.id X)
    (.of_proper isProperMap_id (Homeomorph.refl X).isLocalHomeomorph) Function.surjective_id
    (i := i) x

#print axioms of_proper
#print axioms evalEquiv
#print axioms precompEquiv
#print axioms baseChangeEquiv
#print axioms average_precomp
#print axioms average_pull
#print axioms average_baseChange
#print axioms transfer
#print axioms transfer_pull
#print axioms transfer_baseChange
#print axioms transferH_pullH
#print axioms pullH_injective
#print axioms transferH_baseChange
