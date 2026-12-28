module

public import StackMHS.Duality.EtaleTrace
public import StackMHS.Duality.EtaleFrame
public import StackMHS.Betti.FiniteTransferRelativeFrame
public import StackMHS.Geometry.PD.PairPull

/-!
# Adjointness of normalized transfer

A splitting frame over a proper étale map of pairs computes both transfers.
After pulling both entries to the frame, trace multiplies by the degree of
the frame, while each summand contributes the degree of a sheet evaluation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) {A D E X V U : SFT S}
    {u : D ⟶ X} {v : A ⟶ E} {p : E ⟶ X} {q : A ⟶ D}
    {j : U ⟶ X} {k : V ⟶ E} {t : V ⟶ U} (sq : IsPullback v q p u)
    (opn : IsPullback k t p j) (T : Frame s p)

include opn in
theorem sheet_cart (a : Fin T.size) :
    IsPullback (pullback.fst T.g j) (sheet s opn T a) (T.u a) k := by
  refine IsPullback.of_bot ?_ (sheet_fst s opn T a).symm opn
  rw [T.over, sheet_snd]
  exact IsPullback.of_hasPullback _ _

include opn in
theorem card_fiber_cart (x : U.pt s) :
    Nat.card (fiber s t x) = Nat.card (fiber s p (j.pt x)) :=
  Nat.card_congr (FiniteCover.fiberEquiv (k.an s) (j.an s)
    (SFT.an_comm s opn.w) (cart s opn) x)

variable {d : ℕ} {i m : ℤ} (h : i + m = 2 * (d : ℤ))
    (P : SFT.PDPair u j d) (Q : SFT.PDPair v k d)

include P in
theorem framePair :
    SFT.PDPair (pullback.fst T.g u) (pullback.fst T.g j) d := by
  have := P.proper
  have := P.smooth
  have := etale_of_cart (IsPullback.of_hasPullback T.g j)
  exact ⟨P.toTruePair.of_pullback
    ((IsPullback.of_hasPullback T.g u).map (SFT.forget S))
    ((IsPullback.of_hasPullback T.g j).map (SFT.forget S)),
    by rw [← T.g.over]; infer_instance, (pullback.snd T.g j).smooth_π,
    fun x => ((pullback.snd T.g j).rdim_π x).trans (P.dim _)⟩

include sq in
theorem sheet_pull (a : Fin T.size) (y : relCohom ℚ (u.an s) m) :
    pullPairH s (sheet_fst s sq T a).symm m (pullPairH s sq.w m y) =
      pullPairH s (pullback.condition (f := T.g) (g := u)) m y := by
  simp only [pullPairH, relPullH_comp_apply, ← SFT.comp_an, T.over, sheet_snd]

include opn in
theorem sheet_open_pull (a : Fin T.size) (x : cohom ℚ (U.pt s) i) :
    pullH ℚ ((sheet s opn T a).an s) i (pullH ℚ (t.an s) i x) =
      pullH ℚ ((pullback.snd T.g j).an s) i x := by
  rw [← pullH_comp_apply, ← SFT.comp_an, sheet_snd]

variable [IsProper p.hom] [Etale p.hom]
    [∀ a, IsProper (T.u a).hom] [∀ a, Etale (T.u a).hom]
    {M N : ℕ} (hg : ∀ x, Nat.card (fiber s T.g x) = M)
    (hu : ∀ a x, Nat.card (fiber s (T.u a) x) = N)

include P hg in
omit [IsProper p.hom] [Etale p.hom] [∀ a, IsProper (T.u a).hom] [∀ a, Etale (T.u a).hom] in
theorem frame_pair_pull (x : cohom ℚ (U.pt s) i) (y : relCohom ℚ (u.an s) m) :
    dualPair ((pullback.fst T.g u).an s) ((pullback.fst T.g j).an s) d h
      (pullH ℚ ((pullback.snd T.g j).an s) i x)
      (pullPairH s (pullback.condition (f := T.g) (g := u)) m y) =
    (M : ℚ) * dualPair (u.an s) (j.an s) d h x y := by
  have hp := IsPullback.of_hasPullback T.g j
  have := proper_of_cart hp
  have := etale_of_cart hp
  exact EtaleTrace.dualPair_pull s h (framePair s T P) P _ _ pullback.condition _ hp.w
    (fun z => (card_fiber_cart s hp z).trans (hg _)) x y

include sq opn P Q hu in
omit [IsProper p.hom] [Etale p.hom] in
theorem sheet_pair_pull (a : Fin T.size) (x : cohom ℚ (V.pt s) i) (y : relCohom ℚ (v.an s) m) :
    dualPair ((pullback.fst T.g u).an s) ((pullback.fst T.g j).an s) d h
      (pullH ℚ ((sheet s opn T a).an s) i x)
      (pullPairH s (sheet_fst s sq T a).symm m y) =
    (N : ℚ) * dualPair (v.an s) (k.an s) d h x y := by
  have hp := sheet_cart s opn T a
  have := proper_of_cart hp
  have := etale_of_cart hp
  exact EtaleTrace.dualPair_pull s h (framePair s T P) Q _ _ (sheet_fst s sq T a).symm _ hp.w
    (fun z => (card_fiber_cart s hp z).trans (hu a _)) x y

private theorem average_constant {r : ℕ} (hr : r ≠ 0) (f : Fin r → ℚ) (c : ℚ)
    (hf : ∀ a, f a = c) :
    (Fintype.card (Fin r) : ℚ)⁻¹ • ∑ a, f a = c := by
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast hr) c

section
include sq opn P Q hg hu

theorem frame_relative_adjunction (ht : T.size ≠ 0) (x : cohom ℚ (U.pt s) i)
    (y : relCohom ℚ (v.an s) m) :
    (M : ℚ) * dualPair (u.an s) (j.an s) d h x (relativeH s sq m y) =
      (N : ℚ) * dualPair (v.an s) (k.an s) d h (pullH ℚ (t.an s) i x) y := by
  rw [← frame_pair_pull s T h P hg, relativeH_split, map_smul, map_sum]
  refine average_constant ht _ _ fun a => ?_
  rw [← sheet_open_pull s opn T a]
  exact sheet_pair_pull s sq opn T h P Q hu a _ _

omit [IsProper p.hom] [Etale p.hom] in
theorem frame_ordinary_adjunction [IsProper t.hom] [Etale t.hom] (ht : T.size ≠ 0)
    (x : cohom ℚ (V.pt s) i) (y : relCohom ℚ (u.an s) m) :
    (M : ℚ) * dualPair (u.an s) (j.an s) d h (transferH s t i x) y =
      (N : ℚ) * dualPair (v.an s) (k.an s) d h x (pullPairH s sq.w m y) := by
  have he : pullH ℚ ((pullback.snd T.g j).an s) i (transferH s t i x) =
      (Fintype.card (Fin T.size) : ℚ)⁻¹ • ∑ a, pullH ℚ ((sheet s opn T a).an s) i x :=
    (cover s t).transferH_split ((pullback.snd T.g j).an s)
      (fun a => (sheet s opn T a).an s) (fun a => by rw [← SFT.comp_an, sheet_snd])
      (frameOver s opn T).enumerates x
  rw [← frame_pair_pull s T h P hg, he, map_smul, map_sum,
    LinearMap.smul_apply, LinearMap.sum_apply]
  refine average_constant ht _ _ fun a => ?_
  rw [← sheet_pull s sq T a]
  exact sheet_pair_pull s sq opn T h P Q hu a _ _

end

private theorem degree_cancel (n : ℕ) (a b : ℚ)
    (h : ((n+1).factorial : ℚ) * a = (n.factorial : ℚ) * b) :
    ((n+1 : ℕ) : ℚ) * a = b := by
  apply mul_left_cancel₀ (show (n.factorial : ℚ) ≠ 0 by positivity)
  rw [← mul_assoc, mul_comm (n.factorial : ℚ), ← Nat.cast_mul, ← Nat.factorial_succ]
  exact h

variable {n : ℕ} (deg : ∀ x, Nat.card (fiber s p x) = n+1)
include sq opn P Q deg

/-- The relative transfer is adjoint to ordinary pullback divided by the degree. -/
theorem relative_adjunction (x : cohom ℚ (U.pt s) i) (y : relCohom ℚ (v.an s) m) :
    ((n+1 : ℕ) : ℚ) * dualPair (u.an s) (j.an s) d h x (relativeH s sq m y) =
      dualPair (v.an s) (k.an s) d h (pullH ℚ (t.an s) i x) y :=
  letI : ∀ a, IsProper ((fullFrame s p deg).u a).hom := proper_fullFrame_u s p deg
  letI : ∀ a, Etale ((fullFrame s p deg).u a).hom := etale_fullFrame_u s p deg
  degree_cancel n _ _ (frame_relative_adjunction s sq opn (fullFrame s p deg) h P Q
    (card_fullFrame_g s p deg) (card_fullFrame_u s p deg) (Nat.succ_ne_zero n) x y)

/-- The ordinary transfer is adjoint to relative pullback divided by the degree. -/
theorem ordinary_adjunction [IsProper t.hom] [Etale t.hom] (x : cohom ℚ (V.pt s) i)
    (y : relCohom ℚ (u.an s) m) :
    ((n+1 : ℕ) : ℚ) * dualPair (u.an s) (j.an s) d h (transferH s t i x) y =
      dualPair (v.an s) (k.an s) d h x (pullPairH s sq.w m y) :=
  letI : ∀ a, IsProper ((fullFrame s p deg).u a).hom := proper_fullFrame_u s p deg
  letI : ∀ a, Etale ((fullFrame s p deg).u a).hom := etale_fullFrame_u s p deg
  degree_cancel n _ _ (frame_ordinary_adjunction s sq opn (fullFrame s p deg) h P Q
    (card_fullFrame_g s p deg) (card_fullFrame_u s p deg) (Nat.succ_ne_zero n) x y)

end StackMHS.Betti.FiniteTransfer
