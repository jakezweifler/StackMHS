module

public import StackMHS.Duality.EtaleTracePoints
public import StackMHS.Betti.FiniteTransferComplement
public import StackMHS.Betti.FiniteTransferRelative
public import StackMHS.Betti.Finiteness
import StackMHS.Betti.An.Etale

/-!
# Pullback of traces along finite étale maps of smooth schemes

For any map of proper pairs with proper étale restriction to the open
parts, the pullback of a point class is the sum of the point classes
over its fiber. When that fiber has constant cardinality, simultaneous
pullback in the two entries of the Poincaré pairing scales by this
degree. The compactifying schemes can be singular and the map between
them need not be étale.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti.FiniteTransfer

namespace StackMHS.Betti.EtaleTrace

variable {S : Scheme.{0}} (s : S.pt ℂ)
    {X D U Y E V : SFT S} {b : D ⟶ X} {j : U ⟶ X} {c : E ⟶ Y} {k : V ⟶ Y}
    {d : ℕ} {i l : ℤ} (h : i + l = 2 * (d : ℤ))
    (P : SFT.PDPair b j d) (Q : SFT.PDPair c k d)
    (f : X ⟶ Y) (r : D ⟶ E) (e : b ≫ f = r ≫ c) (t : U ⟶ V)
    (sq : j ≫ f = t ≫ k) [IsProper t.hom] [Etale t.hom]

include sq

/-- Point classes add over the full analytic fiber, which may be empty. -/
theorem point_pull (y : V.pt s) :
    let _ := Fintype.ofFinite (fiber s t y)
    pullPairH s e _ ((Q.compactPair s).point ℚ y) =
      ∑ x : fiber s t y, (P.compactPair s).point ℚ x.val := by
  let _ : Fintype ((t.an s) ⁻¹' {y}) := Fintype.ofFinite (fiber s t y)
  exact relPullH_point ℚ (P.compactPair s) (Q.compactPair s) _ _ (SFT.an_comm s e) _
    (SFT.an_comm s sq) y ((t.an s) ⁻¹' {y}) rfl (fun x _ => t.hom.holIsoAt_an t.over x)

include P in
/-- The trace of a pulled-back point class equals the fiber cardinality. -/
theorem trace_pull_point (y : V.pt s) :
    traceMap ℚ (b.an s) (j.an s) d (pullPairH s e _ ((Q.compactPair s).point ℚ y)) =
      (Nat.card (fiber s t y) : ℚ) :=
  trace_relPullH_point ℚ (P.compactPair s) (Q.compactPair s) _ _ (SFT.an_comm s e) _
    (SFT.an_comm s sq) y ((cover s t).finite y) (fun x _ => t.hom.holIsoAt_an t.over x)

variable {N : ℕ} (hn : ∀ y, Nat.card (fiber s t y) = N)
include P Q hn

/-- Pulling back in top degree scales the trace by the constant degree. -/
theorem trace_pull (a : relCohom ℚ (c.an s) (2*d)) :
    traceMap ℚ (b.an s) (j.an s) d (pullPairH s e _ a) =
      (N : ℚ) * traceMap ℚ (c.an s) (k.an s) d a :=
  trace_relPullH ℚ (P.compactPair s) (Q.compactPair s) _ _ (SFT.an_comm s e) _
    (SFT.an_comm s sq) (t.hom.holIsoAt_an t.over) (cover s t).finite hn a

/-- The same degree formula for the full pairing in complementary degrees. -/
theorem dualPair_pull (x : cohom ℚ (V.pt s) i) (a : relCohom ℚ (c.an s) l) :
    dualPair (b.an s) (j.an s) d h (pullH ℚ (t.an s) i x) (pullPairH s e l a) =
      (N : ℚ) * dualPair (c.an s) (k.an s) d h x a :=
  dualPair_relPullH ℚ (P.compactPair s) (Q.compactPair s) _ _ (SFT.an_comm s e) _
    (SFT.an_comm s sq) h (t.hom.holIsoAt_an t.over) (cover s t).finite hn x a

end StackMHS.Betti.EtaleTrace
