module

import StackMHS.Duality.Filtered

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell OAI.NumberTheory.Transcendence.Betti
open StackMHS StackMHS.Betti
open scoped StackMHS.Betti TensorProduct

#synth KunB
#check @KunB.assembled
#check @BaseGauge.actB_diagonalB
#check @BaseGauge.pd_of_diagonalB
#check @dualPairB_complementary
#check @relativePoincareMHS
#check @poincareMHS
#check @poincareMHS_curry
#check @poincareMHS_perfect
#check @poincareIso
#check @poincareIso_linear

#print axioms KunB.assembled
#print axioms BaseGauge.actB_diagonalB
#print axioms BaseGauge.pd_of_diagonalB
#print axioms dualPairB_castB
#print axioms tripleBilinear_crossB
#print axioms gm_hodge_top
#print axioms gm_piece_top
#print axioms deligneGauge_chi
#print axioms dualPairB_complementary
#print axioms dualPairB_weight_zero
#print axioms dualPairB_hodge_zero
#print axioms relativePoincareMHS
#print axioms relativePoincareMHS_apply
#print axioms poincareMHS
#print axioms poincareMHS_apply
#print axioms poincareMHS_curry
#print axioms poincareMHS_perfect
#print axioms poincareIso
#print axioms poincareIso_linear

noncomputable section

variable {K : Type} [Field K] (s : K →+* ℂ) (U : SchFT K)
    [Nonempty (Compactification U)] [Smooth U.π]

/-- On a smooth open curve the middle pairing lands in ℚ(−1). -/
example (hd : ∀ x : U.X, U.π.rdim x = 1) :
    MHS.Hom ((schemeMHS s 1 U).tensor (compactSupport s 1 U).str) (MHS.tate (-1)) :=
  poincareMHS s U (d := 1) (r := 1) (m := 1) (by decide) hd

/-- The duality isomorphism on a surface has the same underlying evaluation
as integration against a compactly supported class. -/
example (hd : ∀ x : U.X, U.π.rdim x = 2) (x : cohom ℚ (U.pt (Sp.pt s)) 3)
    (y : compactSupport s 1 U) :
    MHSCat.hom (poincareIso s U (d := 2) (r := 3) (m := 1) (by decide) hd).hom x y =
      poincarePairing s U (d := 2) (r := 3) (m := 1) (by decide) x y :=
  poincareMHS_apply s U (d := 2) (r := 3) (m := 1) (by decide) hd x y

/-- Hodge compatibility forces the weight-one part to annihilate W₂ on a surface. -/
example (hd : ∀ x : U.X, U.π.rdim x = 2) {x : cohom ℚ (U.pt (Sp.pt s)) 1}
    {y : compactSupport s 3 U} (hx : x ∈ (schemeMHS s 1 U).W 1)
    (hy : y ∈ (compactSupport s 3 U).str.W 2) :
    poincarePairing s U (d := 2) (r := 1) (m := 3) (by decide) x y = 0 := by
  rw [← poincareMHS_apply s U _ hd]
  exact (poincareMHS s U (d := 2) (r := 1) (m := 3) (by decide) hd).pairing_zero_of_weight_lt
    (i := 1) (j := 2) (by decide) hx hy
