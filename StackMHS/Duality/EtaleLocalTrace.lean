module

public import StackMHS.Duality.EtalePairBaseChange

/-!
# Local traces and invariant partitions

The trace after pullback depends only on the number of sheets over each
point of the open part. Thus a partition of the base splits the pairing,
and an involution preserving those numbers preserves each local pairing.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteTransfer

variable {K : Type} [Field K] (s : K →+* ℂ) {D X U Y : SchFT K}
    {u : D ⟶ X} {j : U ⟶ X} {d : ℕ} {i m : ℤ} (h : i + m = 2 * (d : ℤ))
    (P : SFT.PDPair u j d) (f : Y ⟶ X)

def localTrace (u : D ⟶ X) (j : U ⟶ X) (d : ℕ) :
    relCohom ℚ (u.an (Sp.pt s)) (2*d) →ₗ[ℚ] ℚ :=
  (traceMap ℚ ((pullback.fst f u).an (Sp.pt s)) ((pullback.fst f j).an (Sp.pt s)) d).comp
    (pullPairH (Sp.pt s) (pullback.condition (f := f) (g := u)) _)

section One

variable [IsProper f.hom] [Etale f.hom]
include P

theorem localTrace_point (x : U.pt (Sp.pt s)) :
    localTrace s f u j d ((P.compactPair (Sp.pt s)).point ℚ x) =
      (Nat.card (fiber (Sp.pt s) f (j.pt x)) : ℚ) := by
  have hp := IsPullback.of_hasPullback f j
  have := proper_of_cart hp
  have := etale_of_cart hp
  rw [← card_fiber_cart (Sp.pt s) hp]
  exact EtaleTrace.trace_pull_point _ (basePair f P) P _ _ pullback.condition _ hp.w x

theorem localPair_eq (x : cohom ℚ (U.pt (Sp.pt s)) i)
    (y : relCohom ℚ (u.an (Sp.pt s)) m) :
    localPair f s h u j x y =
      localTrace s f u j d (supportCup (u.an (Sp.pt s)) (j.an (Sp.pt s)) h x y) := by
  unfold localPair localTrace pullPairH
  rw [dualPair_apply, LinearMap.comp_apply, ← ((basePair f P).compactPair (Sp.pt s)).relPullH_supportCup h
    (P.compactPair (Sp.pt s)).toSupportPair _ _ _ _ (SFT.an_comm (Sp.pt s) pullback.condition)]

end One

section Sum

variable {ι : Type} [Fintype ι] {Z : ι → SchFT K} (a : ∀ b, Z b ⟶ X)
    (ha : ∀ b, IsProper (a b).hom) (he : ∀ b, Etale (a b).hom)
    (hs : ∀ x, ∑ b, Nat.card (fiber (Sp.pt s) (a b) x) = 1)
include P ha he hs

theorem sum_localTrace : ∑ b, localTrace s (a b) u j d =
    traceMap ℚ (u.an (Sp.pt s)) (j.an (Sp.pt s)) d := by
  apply LinearMap.ext_on_range ((P.compactPair (Sp.pt s)).span_point ℚ)
  intro x
  rw [LinearMap.sum_apply, (P.compactPair (Sp.pt s)).traceMap_point ℚ]
  simp only [localTrace_point s P, ← Nat.cast_sum, hs, Nat.cast_one]

theorem sum_localPair (x : cohom ℚ (U.pt (Sp.pt s)) i)
    (y : relCohom ℚ (u.an (Sp.pt s)) m) :
    ∑ b, localPair (a b) s h u j x y =
      dualPair (u.an (Sp.pt s)) (j.an (Sp.pt s)) d h x y := by
  simp only [localPair_eq s h P, ← LinearMap.sum_apply,
    sum_localTrace s P a ha he hs, dualPair_apply]

end Sum

section Involution

variable (w : X ⟶ X) (b : D ⟶ D) (e : u ≫ w = b ≫ u)
    (t : U ⟶ U) (c : j ≫ w = t ≫ j) [IsIso t] (ht : t ≫ t = 𝟙 U)
    [IsProper f.hom] [Etale f.hom]
    (inv : ∀ x, Nat.card (fiber (Sp.pt s) f (w.pt x)) = Nat.card (fiber (Sp.pt s) f x))

include ht in
omit [IsIso t] in
private theorem fiber_involution {B : SchFT K} (g : B ⟶ U) (x : U.pt (Sp.pt s)) :
    Nat.card (fiber (Sp.pt s) (g ≫ t) x) = Nat.card (fiber (Sp.pt s) g (t.pt x)) := by
  have hi : Function.Involutive (t.pt (s := Sp.pt s)) := by
    intro z
    rw [← SFT.pt_comp, ht, SFT.pt_id]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun z => by
    rw [SFT.pt_comp, ← hi.injective.eq_iff (a := g.pt z), hi]

include P c ht inv

theorem localTrace_invariant (y : relCohom ℚ (u.an (Sp.pt s)) (2*d)) :
    localTrace s f u j d (pullPairH (Sp.pt s) e _ y) = localTrace s f u j d y := by
  have hp := IsPullback.of_hasPullback f j
  have := proper_of_cart hp
  have := etale_of_cart hp
  have eu : pullback.fst f u ≫ f ≫ w = (pullback.snd f u ≫ b) ≫ u := by
    rw [← Category.assoc, pullback.condition, Category.assoc, e, Category.assoc]
  have ej : pullback.fst f j ≫ f ≫ w = (pullback.snd f j ≫ t) ≫ j := by
    rw [← Category.assoc, pullback.condition, Category.assoc, c, Category.assoc]
  suffices (localTrace s f u j d).comp (pullPairH (Sp.pt s) e _) = localTrace s f u j d from
    DFunLike.congr_fun this y
  apply LinearMap.ext_on_range ((P.compactPair (Sp.pt s)).span_point ℚ)
  intro x
  rw [LinearMap.comp_apply, localTrace_point s P]
  have : IsProper (pullback.snd f j ≫ t).hom := by rw [SFT.comp_hom]; infer_instance
  have : Etale (pullback.snd f j ≫ t).hom := by rw [SFT.comp_hom]; infer_instance
  have hz := EtaleTrace.trace_pull_point (Sp.pt s) (basePair f P) P _ _ eu _ ej x
  rw [fiber_involution s t ht, card_fiber_cart _ hp, ← SFT.pt_comp, ← c, SFT.pt_comp, inv] at hz
  simpa only [localTrace, LinearMap.comp_apply, pullPairH, relPullH_comp_apply, SFT.comp_an] using hz

theorem localPair_invariant (x : cohom ℚ (U.pt (Sp.pt s)) i)
    (y : relCohom ℚ (u.an (Sp.pt s)) m) :
    localPair f s h u j (pullH ℚ (t.an (Sp.pt s)) i x) (pullPairH (Sp.pt s) e m y) =
      localPair f s h u j x y := by
  rw [localPair_eq s h P, localPair_eq s h P,
    ← (P.compactPair (Sp.pt s)).relPullH_supportCup h
      (P.compactPair (Sp.pt s)).toSupportPair _ _ _ _ (SFT.an_comm (Sp.pt s) c)]
  exact localTrace_invariant s P f w b e t c ht inv _

end Involution
end StackMHS.Betti.FiniteTransfer
