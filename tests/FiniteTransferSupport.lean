import StackMHS.Hodge.FiniteTransferSupport

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open StackMHS StackMHS.Betti StackMHS.ProperPair

example {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {V E : SchFT K}
    (N : ProperPair V) (p : E ⟶ N.ambient) [IsProper p.hom] [Etale p.hom] [Surjective p.hom]
    [Nonempty (Compactification V)] [Nonempty (Compactification (pullback p N.j))]
    [IsProper (pullback.snd p N.j).hom] :
    properPull s i (pullback.snd p N.j) ≫
      supportTransfer s i (M := N.pullPair p) (N := N) (p := p)
        (q := pullback.snd p N.inclusion) (IsPullback.of_hasPullback p N.inclusion) = 𝟙 _ :=
  properPull_transfer s i (M := N.pullPair p) (N := N) (p := p)
    (q := pullback.snd p N.inclusion) (g := pullback.snd p N.j)
    (IsPullback.of_hasPullback p N.inclusion) pullback.condition

#print axioms pullPair
#print axioms supportTransfer
#print axioms properPull_transfer
#print axioms supportTransfer_forget
#print axioms supportTransfer_openPush
#print axioms supportTransfer_localization
#print axioms supportTransfer_baseChange
#print axioms supportTransfer_refinement
