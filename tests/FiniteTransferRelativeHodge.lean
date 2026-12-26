import StackMHS.Hodge.FiniteTransferRelative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open StackMHS.Betti StackMHS.Betti.FiniteTransfer

example {K : Type} [Field K] (s : K →+* ℂ) {D X E : SchFT K}
    (u : D ⟶ X) (p : E ⟶ X) [IsFinite p.hom] [Etale p.hom] [Surjective p.hom]
    (i : ℤ) :
    (relativeMorphism s (IsPullback.of_hasPullback p u) i).comp
      (relativePull s i (pullback.fst p u) u p (pullback.snd p u) pullback.condition.symm) =
      StackMHS.MHS.Hom.id _ :=
  relativeMorphism_pull s _ i

#print axioms relativeFramePull_apply
#print axioms relativeMorphism
#print axioms relativeMorphism_pull
#print axioms relativeMorphism_projection
#print axioms relativeMorphism_delta
#print axioms relative_baseChange
#print axioms relativeMorphism_baseChange
