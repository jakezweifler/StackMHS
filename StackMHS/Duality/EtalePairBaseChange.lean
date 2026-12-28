module

public import StackMHS.Duality.EtaleAdjunction
public import StackMHS.Hodge.FiniteTransferRelative

/-!
# Localizing the transfer identities on the base

For a proper étale map f into the ambient scheme, evaluate a pairing after
pulling both classes to f. This lets us use the constant degree identities
over individual open-and-closed pieces of the base.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteTransfer

variable {K : Type} [Field K] {A D E X V U Y : SchFT K}
    {u : D ⟶ X} {v : A ⟶ E} {p : E ⟶ X} {q : A ⟶ D}
    {j : U ⟶ X} {k : V ⟶ E} {t : V ⟶ U} (sq : IsPullback v q p u)
    (opn : IsPullback k t p j) (f : Y ⟶ X)

/-- Pull a square of closed or open subschemes back from X to Y. -/
def baseMap : pullback (pullback.fst p f) v ⟶ pullback f u :=
  pullback.lift (pullback.fst _ _ ≫ pullback.snd _ _) (pullback.snd _ _ ≫ q) (by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, pullback.condition,
      Category.assoc, sq.w, Category.assoc])

@[reassoc] theorem baseMap_fst :
    baseMap sq f ≫ pullback.fst f u = pullback.fst _ _ ≫ pullback.snd p f :=
  pullback.lift_fst ..

@[reassoc] theorem baseMap_snd :
    baseMap sq f ≫ pullback.snd f u = pullback.snd _ _ ≫ q :=
  pullback.lift_snd ..

include sq in
theorem baseMap_square :
    IsPullback (pullback.fst _ _) (baseMap sq f) (pullback.snd p f) (pullback.fst f u) := by
  refine IsPullback.of_bot ?_ (baseMap_fst sq f).symm (IsPullback.of_hasPullback f u)
  rw [← pullback.condition, baseMap_snd]
  exact (IsPullback.of_hasPullback _ _).paste_vert sq

include sq in
theorem baseMap_vertical :
    IsPullback (pullback.snd _ _) (baseMap sq f) q (pullback.snd f u) := by
  refine IsPullback.of_right ?_ (baseMap_snd sq f).symm sq
  rw [← pullback.condition, ← pullback.condition (f := f) (g := u)]
  exact (baseMap_square sq f).paste_horiz (IsPullback.of_hasPullback p f)

variable {d : ℕ} (P : SFT.PDPair u j d) (Q : SFT.PDPair v k d)
    [IsProper f.hom] [Etale f.hom]

include P in
theorem basePair :
    SFT.PDPair (pullback.fst f u) (pullback.fst f j) d := by
  have := P.proper
  have := P.smooth
  have := etale_of_cart (IsPullback.of_hasPullback f j)
  exact ⟨P.toTruePair.of_pullback (SFT.isPullback_hom (.of_hasPullback f u))
    (SFT.isPullback_hom (.of_hasPullback f j)),
    by rw [← f.over]; infer_instance, (pullback.snd f j).smooth_π,
    fun x => ((pullback.snd f j).rdim_π x).trans (P.dim _)⟩

variable (s : K →+* ℂ) {i m : ℤ} (h : i + m = 2 * (d : ℤ))

/-- Evaluate the pairing on the inverse image of the pair along f. -/
def localPair (u : D ⟶ X) (j : U ⟶ X)
    (x : cohom ℚ (U.pt (Sp.pt s)) i) (y : relCohom ℚ (u.an (Sp.pt s)) m) : ℚ :=
  dualPair ((pullback.fst f u).an (Sp.pt s)) ((pullback.fst f j).an (Sp.pt s)) d h
    (pullH ℚ ((pullback.snd f j).an (Sp.pt s)) i x)
    (pullPairH (Sp.pt s) (pullback.condition (f := f) (g := u)) m y)

variable [IsProper p.hom] [Etale p.hom] {n : ℕ}
    (deg : ∀ x, Nat.card (fiber (Sp.pt s) p (f.pt x)) = n+1)

include sq in
omit [IsProper f.hom] [Etale f.hom] in
theorem baseMap_transfer (y : relCohom ℚ (v.an (Sp.pt s)) m) :
    pullPairH (Sp.pt s) (pullback.condition (f := f) (g := u)) m
      (relativeH (Sp.pt s) sq m y) =
    letI := proper_of_cart (IsPullback.of_hasPullback p f)
    letI := etale_of_cart (IsPullback.of_hasPullback p f)
    relativeH (Sp.pt s) (baseMap_square sq f) m
      (pullPairH (Sp.pt s) (pullback.condition (f := pullback.fst p f) (g := v)) m y) := by
  have := proper_of_cart (IsPullback.of_hasPullback p f)
  have := etale_of_cart (IsPullback.of_hasPullback p f)
  exact DFunLike.congr_fun (congrArg MHS.Hom.toLinearMap
    (relativeMorphism_baseChange s sq m (baseMap_square sq f)
      pullback.condition.symm pullback.condition.symm
      (IsPullback.of_hasPullback p f) (baseMap_vertical sq f))) y |>.symm

include P Q opn sq deg

theorem local_relative_adjunction (x : cohom ℚ (U.pt (Sp.pt s)) i)
    (y : relCohom ℚ (v.an (Sp.pt s)) m) :
    ((n+1 : ℕ) : ℚ) * localPair f s h u j x (relativeH (Sp.pt s) sq m y) =
      localPair (pullback.fst p f) s h v k (pullH ℚ (t.an (Sp.pt s)) i x) y := by
  have := proper_of_cart (IsPullback.of_hasPullback p f)
  have := etale_of_cart (IsPullback.of_hasPullback p f)
  have := proper_of_cart (IsPullback.of_hasPullback p f).flip
  have := etale_of_cart (IsPullback.of_hasPullback p f).flip
  have hc := fun z => (card_fiber_cart (Sp.pt s) (IsPullback.of_hasPullback p f) z).trans (deg _)
  unfold localPair
  rw [baseMap_transfer sq f s, relative_adjunction (Sp.pt s) (baseMap_square sq f)
    (baseMap_square opn f) h (basePair f P) (basePair _ Q) hc,
    ← pullH_comp_apply, ← pullH_comp_apply, ← SFT.comp_an, ← SFT.comp_an, baseMap_snd]

theorem local_ordinary_adjunction [IsProper t.hom] [Etale t.hom]
    (x : cohom ℚ (V.pt (Sp.pt s)) i) (y : relCohom ℚ (u.an (Sp.pt s)) m) :
    ((n+1 : ℕ) : ℚ) * localPair f s h u j (transferH (Sp.pt s) t i x) y =
      localPair (pullback.fst p f) s h v k x (pullPairH (Sp.pt s) sq.w m y) := by
  have := proper_of_cart (IsPullback.of_hasPullback p f)
  have := etale_of_cart (IsPullback.of_hasPullback p f)
  have := proper_of_cart (IsPullback.of_hasPullback p f).flip
  have := etale_of_cart (IsPullback.of_hasPullback p f).flip
  have := proper_of_cart (baseMap_vertical opn f)
  have := etale_of_cart (baseMap_vertical opn f)
  have hc := fun z => (card_fiber_cart (Sp.pt s) (IsPullback.of_hasPullback p f) z).trans (deg _)
  unfold localPair
  rw [← transferH_baseChange (Sp.pt s) (baseMap_vertical opn f),
    ordinary_adjunction (Sp.pt s) (baseMap_square sq f) (baseMap_square opn f) h
      (basePair f P) (basePair _ Q) hc]
  simp only [pullPairH, relPullH_comp_apply, ← SFT.comp_an, baseMap_snd, pullback.condition]

end StackMHS.Betti.FiniteTransfer
