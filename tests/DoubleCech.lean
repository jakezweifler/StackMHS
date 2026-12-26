import StackMHS.Descent.DoubleCechScheme

/-! Run via `lake env lean tests/DoubleCech.lean`. -/

open CategoryTheory AlgebraicGeometry
open StackMHS.Descent StackMHS.Descent.DoubleCech
open StackMHS.Descent.CechBaseChange (nerve)

#check @CechBaseChange.isPullback
#check @Family.isPullback
#check @exchange
#check @common_toBase
#check @transfer_fromBase
#check @transfer_cocycle
#check @schemeTransfer_cocycle
#check @compare_cocycle
#check @pullS_eq_compare

#print axioms CechBaseChange.isPullback
#print axioms Family.isPullback
#print axioms exchange
#print axioms exchange_inverse
#print axioms common_toBase
#print axioms common_fromBase
#print axioms transfer_fromBase
#print axioms transfer_independent
#print axioms transfer_cocycle
#print axioms pullS_eq_transfer
#print axioms over_surjective
#print axioms over_etale
#print axioms over_smooth
#print axioms bijective_fromFirst
#print axioms schemeTransfer_fromBase
#print axioms schemeTransfer_independent
#print axioms schemeTransfer_cocycle
#print axioms compare_cocycle
#print axioms pullS_eq_compare
#print axioms compare_self
#print axioms compare_symm

noncomputable section Examples

variable {K : Type} [Field K] (s : K →+* ℂ) (a : ℤ) {A B D S : SchFT K}
    (p : A ⟶ S) (q : B ⟶ S) (r : D ⟶ S)
    [Surjective p.hom] [Etale p.hom] [Surjective q.hom] [Etale q.hom]
    [Surjective r.hom] [Etale r.hom]

/-- The smooth transfer applies in particular to étale atlases. -/
example :
    SimplicialBetti.HB (Sp.pt s) ℚ (nerve q) a ≃ₗ[ℚ] SimplicialBetti.HB (Sp.pt s) ℚ (nerve p) a :=
  DoubleCech.compare (Sp.pt s) ℚ a p q

/-- Three different étale covers satisfy the cocycle over integral coefficients. -/
example :
    (DoubleCech.compare (Sp.pt s) ℤ a q r).trans (DoubleCech.compare (Sp.pt s) ℤ a p q) =
      DoubleCech.compare (Sp.pt s) ℤ a p r :=
  compare_cocycle (Sp.pt s) ℤ a p q r

/-- Different actual refinements over the identity induce the same map. -/
example (f g : Arrow.mk p ⟶ Arrow.mk q) (hf : f.right = 𝟙 S) (hg : g.right = 𝟙 S) :
    SimplicialBetti.pullB (Sp.pt s) ℚ a (Arrow.mapCechNerve f) =
      SimplicialBetti.pullB (Sp.pt s) ℚ a (Arrow.mapCechNerve g) :=
  (pullS_eq_compare (Sp.pt s) ℚ a p q f hf).trans (pullS_eq_compare (Sp.pt s) ℚ a p q g hg).symm

end Examples
