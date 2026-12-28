import StackMHS.Hodge.EtaleSimplicialSmooth

open CategoryTheory AlgebraicGeometry StackMHS.Betti StackMHS.Betti.EtaleSimplicial
open StackMHS.Weights.SimplicialTower
open scoped Simplicial

#check scheme_weightZero
#check smoothComponentWeightZeroIso
#check smoothComponentWeightZeroIso_naturality
#check weightZero_of_smooth

#print axioms StackMHS.Betti.cech_endpoints_etale
#print axioms StackMHS.Betti.scheme_weightZero_of_cover
#print axioms StackMHS.Betti.exists_affine_etale
#print axioms StackMHS.Betti.scheme_weightZero
#print axioms StackMHS.Weights.SimplicialTower.smoothPositiveHigherRows
#print axioms StackMHS.Weights.SimplicialTower.smoothWeightZeroIso
#print axioms StackMHS.Weights.SimplicialTower.smoothComponentWeightZeroIso
#print axioms StackMHS.Weights.SimplicialTower.smoothComponentWeightZeroIso_naturality
#print axioms StackMHS.Weights.SimplicialTower.isIso_weightZero_of_smooth
#print axioms StackMHS.Betti.EtaleSimplicial.weightZero_of_smooth

-- No quasi-projectivity conditions on the schemes.
example {K : Type} [Field K] (s : K →+* ℂ) (Y : SimplicialObject (SchFT K))
    [Smooth (Y _⦋0⦌).π] [Etale (Y.δ (0 : Fin 2)).hom] [Etale (Y.δ (1 : Fin 2)).hom]
    (pb : ∀ {p : ℕ} (i : Fin (p + 2)), IsPullback (Y.δ i.succ) (Y.δ 0) (Y.δ 0) (Y.δ i))
    (n : ℕ) (hn : 0 < n) :
    (simplicialMHS s n Y).W 0 = ⊥ := weightZero_of_smooth s Y pb n hn
