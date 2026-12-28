module

import StackMHS.Duality.EtaleTraceCompact

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Betti
open StackMHS StackMHS.Betti StackMHS.Betti.EtaleTrace
open StackMHS.Betti.FiniteTransfer

#check theta_sum
#check relPullH_point
#check point_pull
#check trace_pull_point
#check trace_pull
#check dualPair_pull
#check poincarePairing_etale

#print axioms StackMHS.Betti.EtaleTrace.subPull_zero
#print axioms StackMHS.Betti.EtaleTrace.theta_sum
#print axioms StackMHS.Betti.EtaleTrace.relPullH_point
#print axioms StackMHS.Betti.EtaleTrace.trace_relPullH
#print axioms StackMHS.Betti.EtaleTrace.dualPair_relPullH
#print axioms StackMHS.Betti.EtaleTrace.point_pull
#print axioms StackMHS.Betti.EtaleTrace.trace_pull_point
#print axioms StackMHS.Betti.EtaleTrace.trace_pull
#print axioms StackMHS.Betti.EtaleTrace.dualPair_pull
#print axioms StackMHS.Betti.poincareOn_etale
#print axioms StackMHS.Betti.poincarePairing_etale

variable {S : Scheme.{0}} (s : S.pt ℂ)
    {X D U Y E V : SFT S} {b : D ⟶ X} {j : U ⟶ X} {c : E ⟶ Y} {k : V ⟶ Y}
    {d : ℕ} {i l : ℤ} (h : i + l = 2 * (d : ℤ))
    (P : SFT.PDPair b j d) (Q : SFT.PDPair c k d)
    (f : X ⟶ Y) (r : D ⟶ E) (e : b ≫ f = r ≫ c) (t : U ⟶ V)
    (sq : j ≫ f = t ≫ k) [IsProper t.hom] [Etale t.hom]

include sq P Q

-- Degree one recovers the original invariance statement on the open.
example (hn : ∀ y, Nat.card (fiber s t y) = 1)
    (x : cohom ℚ (V.pt s) i) (a : relCohom ℚ (c.an s) l) :
    dualPair (b.an s) (j.an s) d h (pullH ℚ (t.an s) i x) (pullPairH s e l a) =
      dualPair (c.an s) (k.an s) d h x a := by
  rw [dualPair_pull s h P Q f r e t sq hn, Nat.cast_one, one_mul]

-- No global degree assumption is needed to evaluate at an omitted point.
example (y : V.pt s) (hy : y ∉ Set.range (t.an s)) :
    traceMap ℚ (b.an s) (j.an s) d (pullPairH s e _ ((Q.compactPair s).point ℚ y)) = 0 := by
  have : IsEmpty (fiber s t y) := ⟨fun x => hy ⟨x.val, x.property⟩⟩
  rw [trace_pull_point s P Q f r e t sq y, Nat.card_of_isEmpty, Nat.cast_zero]
