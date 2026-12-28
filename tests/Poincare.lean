module

import StackMHS.Duality.Basic

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti
open StackMHS StackMHS.Betti
open scoped StackMHS.Betti

#synth Poincare
#synth TracePurity
#synth SupportProducts
#synth Purity
#check @Poincare.assembled
#check @CompactPair.isInverse
#check @CompactPair.dualPair_relPullH
#check @poincarePairing_perfect
#check @poincarePairing_model
#check @poincarePairing_pull
#check @poincarePairing_invariant
#check @poincareEquiv
#check @poincareDuality
#print axioms Purity.assembled
#print axioms TracePurity.assembled
#print axioms SupportProducts.assembled
#print axioms Poincare.assembled
#print axioms CompactPair.isInverse
#print axioms TensorProduct.IsInverse.isPerfPair
#print axioms CompactPair.dualPair_relPullH
#print axioms Compactification.pdPair
#print axioms poincareOn_perfect
#print axioms poincareOn_pull
#print axioms poincareOn_refine
#print axioms poincarePairing_model
#print axioms poincarePairing_perfect
#print axioms poincarePairing_pull
#print axioms poincarePairing_invariant
#print axioms poincareEquiv
#print axioms poincareEquiv_apply
#print axioms poincareDuality

noncomputable section

variable {K : Type} [Field K] (s : K →+* ℂ) (U : SchFT K)

/-- In dimension zero proper étale schemes are self-dual in degree zero. -/
example [Etale U.π] [IsProper U.π] :
    letI : Nonempty (Compactification U) := ⟨Compactification.identity U⟩
    cohom ℚ (U.pt (Sp.pt s)) 0 ≃ₗ[ℚ] Module.Dual ℚ (compactSupport s 0 U) := by
  letI : Nonempty (Compactification U) := ⟨Compactification.identity U⟩
  exact poincareEquiv s U (n := 0) (i := 0) (j := 0) (by decide) (fun x => U.π.rdim_of_etale x)

/-- A smooth quasi-projective surface needs no supplied compactification. -/
example [CharZero K] [Smooth U.π] [IsQuasiProjective U.π]
    (hd : ∀ x : U.X, U.π.rdim x = 2) :
    letI := Compactification.exists_of_smooth U
    cohom ℚ (U.pt (Sp.pt s)) 1 ≃ₗ[ℚ] Module.Dual ℚ (compactSupport s 3 U) := by
  letI := Compactification.exists_of_smooth U
  exact poincareEquiv s U (n := 2) (i := 1) (j := 3) (by decide) hd

/-- The graph argument applies to an arbitrary automorphism of the open. -/
example [Nonempty (Compactification U)] [Smooth U.π]
    (hd : ∀ x : U.X, U.π.rdim x = 1) (g : U ≅ U)
    (x : cohom ℚ (U.pt (Sp.pt s)) 1) (y : compactSupport s 1 U) :
    poincareDuality s U 1 hd 1 (pullH ℚ (g.hom.an (Sp.pt s)) 1 x)
        (MHSCat.hom (properPull s 1 g.hom) y) = poincareDuality s U 1 hd 1 x y :=
  poincarePairing_pull s (d := 1) (by decide) hd hd g.hom x y
