import StackMHS.Betti.FiniteTransferScheme

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti.FiniteTransfer

example {S : Scheme.{0}} (s : S.pt ℂ) {E X : SFT S} (p : E ⟶ X)
    [IsFinite p.hom] [Etale p.hom] [Surjective p.hom] (i : ℤ) :
    Function.Injective (pullH ℚ (p.an s) i) := pullH_injective s p i

#print axioms cover
#print axioms transfer_pull
#print axioms transferH_pullH
#print axioms pullH_injective
#print axioms cart
#print axioms transfer_baseChange
#print axioms transferH_baseChange
