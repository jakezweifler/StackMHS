import StackMHS.Hodge.EtaleSimplicial

open CategoryTheory AlgebraicGeometry StackMHS.Betti StackMHS.Betti.EtaleSimplicial
open scoped Simplicial

#check exists_invariant_finite
#check inclusion_square
#check restrict_transfer
#check weightZeroIso_of_dense
#check weightZero_vanishes
#check weightZero_of_faces

#print axioms StackMHS.Betti.EtaleSimplicial.saturation_invariant
#print axioms StackMHS.Betti.EtaleSimplicial.exists_invariant_finite
#print axioms StackMHS.Betti.EtaleSimplicial.inclusion_square
#print axioms StackMHS.Betti.EtaleSimplicial.restrict_cartesian
#print axioms StackMHS.Betti.EtaleSimplicial.restrict_transfer
#print axioms StackMHS.Betti.EtaleSimplicial.inclusion_components
#print axioms StackMHS.Betti.EtaleSimplicial.weightZeroIso_of_dense
#print axioms StackMHS.Betti.EtaleSimplicial.weightZero_vanishes
#print axioms StackMHS.Betti.EtaleSimplicial.weightZero_of_faces

example {K : Type} [Field K] (s : K →+* ℂ) (Y : SimplicialObject (SchFT K))
    [Smooth (Y _⦋0⦌).π] [IsQuasiProjective (Y _⦋0⦌).π] [IsQuasiProjective (Y _⦋1⦌).π]
    [Etale (Y.δ (0 : Fin 2)).hom] [Etale (Y.δ (1 : Fin 2)).hom]
    (pb : ∀ {p : ℕ} (i : Fin (p + 2)), IsPullback (Y.δ i.succ) (Y.δ 0) (Y.δ 0) (Y.δ i)) :
    (simplicialMHS s 1 Y).W 0 = ⊥ := weightZero_of_faces s Y pb 1 (by decide)
