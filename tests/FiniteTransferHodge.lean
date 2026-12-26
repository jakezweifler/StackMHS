import StackMHS.Hodge.FiniteTransfer

open AlgebraicGeometry CategoryTheory StackMHS.Betti
open StackMHS.Betti.FiniteTransfer

example {K : Type} [Field K] (s : K →+* ℂ) {E X : SchFT K} (p : E ⟶ X)
    [IsFinite p.hom] [Etale p.hom] [Surjective p.hom] (i : ℤ) (n : ℤ) :
    ((schemeMHS s i E).W n).map (transferH (Sp.pt s) p i) = (schemeMHS s i X).W n := by
  have hs : Function.Surjective (morphism s p i).toLinearMap :=
    fun x => ⟨(schemePull s i p).toLinearMap x, transferH_pullH (Sp.pt s) p x⟩
  change ((schemeMHS s i E).W n).map (morphism s p i).toLinearMap = _
  rw [StackMHS.MHS.Hom.strictW, LinearMap.range_eq_top.mpr hs, top_inf_eq]

#print axioms frame_covers
#print axioms frame_detects
#print axioms framePull_apply
#print axioms morphism
#print axioms morphism_linear
#print axioms morphism_pull
#print axioms morphism_baseChange
