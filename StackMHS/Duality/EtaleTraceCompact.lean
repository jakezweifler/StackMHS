module

public import StackMHS.Duality.EtaleTrace
public import StackMHS.Duality.Poincare

/-!
# The degree formula on compactly supported cohomology

Compute the source of a finite étale pullback on a graph closure over
any target compactification. The simultaneous pullback formula for
Poincaré duality then needs no particular extension of the open map.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Compactification
open scoped StackMHS.Compactification.Extension StackMHS.Betti

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) {U V : SchFT K}
    [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    [Smooth U.π] [Smooth V.π] {d : ℕ} {r m : ℤ} (h : r + m = 2 * (d : ℤ))
    (hu : ∀ x : U.X, U.π.rdim x = d) (hv : ∀ x : V.X, V.π.rdim x = d)
    (g : U ⟶ V) [IsProper g.hom] [Etale g.hom]
    {N : ℕ} (hn : ∀ y, Nat.card (FiniteTransfer.fiber (Sp.pt s) g y) = N)

include hu hv hn

/-- The formula on a chosen extension of a finite étale map. -/
theorem poincareOn_etale {A : Compactification U} {B : Compactification V}
    (l : Extension A B g) (x : cohom ℚ (V.pt (Sp.pt s)) r) (y : compactSupport s m V) :
    poincareOn s h A (pullH ℚ (g.an (Sp.pt s)) r x) (MHSCat.hom (properPull s m g) y) =
      (N : ℚ) * poincareOn s h B x y := by
  have eq := congrArg (fun f => MHSCat.hom f y) (properPull_model s m l)
  change dualPair (R := ℚ) _ _ d h _ (MHSCat.hom (properPull s m g ≫
    (compactSupportIso s m U A).hom) y) = _
  rw [eq]
  exact EtaleTrace.dualPair_pull (Sp.pt s) h (A.pdPair hu) (B.pdPair hv)
    l.map l.boundaryMap l.boundary_comm.symm g l.comm hn x
    (MHSCat.hom (compactSupportIso s m V B).hom y)

/-- For any proper étale map of constant analytic degree, simultaneous
pullback scales the canonical Poincaré pairing by the degree. -/
theorem poincarePairing_etale
    (x : cohom ℚ (V.pt (Sp.pt s)) r) (y : compactSupport s m V) :
    poincarePairing s U h (pullH ℚ (g.an (Sp.pt s)) r x) (MHSCat.hom (properPull s m g) y) =
      (N : ℚ) * poincarePairing s V h x y := by
  let A := Classical.arbitrary (Compactification U)
  let B := Classical.arbitrary (Compactification V)
  rw [poincarePairing_model s h hu (graphClosure A B g)]
  exact poincareOn_etale s h hu hv g hn (graphSecond A B g) x y

end StackMHS.Betti
