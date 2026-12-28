module

public import StackMHS.Duality.Poincare
public import StackMHS.Duality.CellPairing
public import StackMHS.Duality.Orthogonality
public import StackMHS.Hodge.Pairing

/-!
# Poincaré duality in rational mixed Hodge structures

Lift the pairing on cells using the two orthogonality results, transport it
to singular cohomology and use the canonical comparison of compact supports
with the relative group. Its underlying pairing is the topological one,
so perfectness gives an isomorphism with the Tate-twisted dual.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell OAI.NumberTheory.Transcendence.Betti
open scoped TensorProduct

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ)

section Pair

variable {U X D : SchFT K} {b : D ⟶ X} {j : U ⟶ X} {d : ℕ} {r m : ℤ}
    (p : SFT.PDPair b j d) (h : r + m = 2 * (d : ℤ))

/-- Duality for an arbitrary proper pair with smooth open complement. -/
def relativePoincareMHS :
    MHS.Hom ((schemeMHS s r U).tensor (relativeMHS s m b)) (MHS.tate (-(d : ℤ))) :=
  (cellTatePairing s (single U) (pair b) r m d
    (dualPairB (Sp.pt s) ℚ b j d h) (dualPairB (Sp.pt s) ℂ b j d h)
    (dualPairB_castB (Sp.pt s) ℚ p ℂ h)
    (dualPairB_weight_zero s p h) (dualPairB_hodge_zero s p h)).comp
      ((MHSCat.hom (singleIso s r U).inv).tensor (MHSCat.hom (pairIso s m b).inv))

@[simp] theorem relativePoincareMHS_apply
    (x : cohom ℚ (U.pt (Sp.pt s)) r) (y : relCohom ℚ (b.an (Sp.pt s)) m) :
    relativePoincareMHS s p h (x ⊗ₜ[ℚ] y) =
      dualPair (R := ℚ) (b.an (Sp.pt s)) (j.an (Sp.pt s)) d h x y := by
  change dualPairB (Sp.pt s) ℚ b j d h
    ((cellMHS (single U) s r).transportFrom (singleB _ _ _ U) x)
    ((cellMHS (pair b) s m).transportFrom (pairB _ _ _ b) y) = _
  rw [MHS.transportFrom_apply, MHS.transportFrom_apply, dualPairB_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Pair

variable (U : SchFT K) [Nonempty (Compactification U)]
    {d : ℕ} {r m : ℤ} (h : r + m = 2 * (d : ℤ)) [Smooth U.π]
    (hd : ∀ x : U.X, U.π.rdim x = d)

/-- Trace of cup product, valued in ℚ(−d) with its mixed Hodge structure. -/
def poincareMHS : MHS.Hom ((schemeMHS s r U).tensor (compactSupport s m U).str)
    (MHS.tate (-(d : ℤ))) :=
  let A := Classical.arbitrary (Compactification U)
  (relativePoincareMHS s (A.pdPair hd) h).comp
    ((MHS.Hom.id _).tensor (MHSCat.hom (compactSupportIso s m U A).hom))

@[simp] theorem poincareMHS_apply (x : cohom ℚ (U.pt (Sp.pt s)) r) (y : compactSupport s m U) :
    poincareMHS s U h hd (x ⊗ₜ[ℚ] y) = poincarePairing s U h x y :=
  let A := Classical.arbitrary (Compactification U)
  relativePoincareMHS_apply s (A.pdPair hd) h x (MHSCat.hom (compactSupportIso s m U A).hom y)

@[simp] theorem poincareMHS_curry :
    TensorProduct.curry (poincareMHS s U h hd).toLinearMap = poincarePairing s U h :=
  LinearMap.ext fun x => LinearMap.ext (poincareMHS_apply s U h hd x)

theorem poincareMHS_perfect :
    (TensorProduct.curry (poincareMHS s U h hd).toLinearMap).IsPerfPair := by
  rw [poincareMHS_curry]
  exact poincarePairing_perfect s U h hd

/-- Duality as a canonical isomorphism of mixed Hodge structures. -/
def poincareIso : MHSCat.of (schemeMHS s r U) ≅
    MHSCat.of ((compactSupport s m U).str.dual.twist (-(d : ℤ))) where
  hom := (poincareMHS s U h hd).curryTate
  inv := (poincareMHS s U h hd).curryTateInv (poincareMHS_perfect s U h hd)
  hom_inv_id := MHS.Hom.curryTateInv_comp _ _
  inv_hom_id := MHS.Hom.curryTate_comp _ _

theorem poincareIso_linear :
    (MHSCat.hom (poincareIso s U h hd).hom).toLinearMap =
      (poincareEquiv s U h hd).toLinearMap :=
  poincareMHS_curry s U h hd

end StackMHS.Betti
