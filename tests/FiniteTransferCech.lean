import StackMHS.Hodge.FiniteTransferCech
import StackMHS.Hodge.ExactFunctor

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open StackMHS StackMHS.Betti StackMHS.Betti.FiniteTransfer StackMHS.ProperPair

-- The split equalizer remains an equalizer on every weight level.
noncomputable example {K : Type} [Field K] (s : K →+* ℂ) (i w : ℤ)
    {U V : SchFT K} {M : ProperPair U} {N : ProperPair V}
    {p : M.ambient ⟶ N.ambient} {q : M.boundary ⟶ N.boundary} {g : U ⟶ V}
    [IsProper p.hom] [Etale p.hom] [Surjective p.hom] [IsProper g.hom]
    [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    [Nonempty (Compactification (pullback g g))]
    (sq : IsPullback M.inclusion q p N.inclusion) (ho : IsPullback M.j g p N.j) :
    IsLimit (((supportSplitEqualizer s i sq ho).map (MHSCat.weight w)).asFork) :=
  ((supportSplitEqualizer s i sq ho).map (MHSCat.weight w)).isEqualizer

#print axioms kernelMap
#print axioms kernelSquare
#print axioms relativeSplitEqualizer
#print axioms StackMHS.ProperPair.kernelPair
#print axioms supportSplitEqualizer
