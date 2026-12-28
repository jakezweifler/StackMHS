module

public import StackMHS.Duality.Character
public import StackMHS.Duality.Kunneth
public import StackMHS.Duality.DeligneGauge

/-!
# The complementary Hodge types of Poincaré duality

The graph class transforms by the d-th power of the Tate character. The
inverse-tensor identity gives the same covariance for the pairing. Testing
the two coordinates of the Deligne splitting shows that the pairing can be
nonzero only on summands whose bidegrees add to (d,d). Taking sums gives
the two filtration inequalities needed for a rational MHS morphism.
-/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell OAI.NumberTheory.Transcendence.Groups

namespace StackMHS.Betti

private theorem two_zpow_inj : Function.Injective (fun i : ℤ => (2 : ℂ) ^ i) := by
  intro i j e
  apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using e

private theorem vanish_on_parts {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module ℂ M] [Module ℂ N] (q : M →ₗ[ℂ] N →ₗ[ℂ] ℂ)
    {A : ℤ × ℤ → Submodule ℂ M} {B : ℤ × ℤ → Submodule ℂ N}
    {P Q : ℤ × ℤ → Prop}
    (h : ∀ u, P u → ∀ v, Q v → ∀ x ∈ A u, ∀ y ∈ B v, q x y = 0) :
    ∀ x ∈ DirectSum.part A P, ∀ y ∈ DirectSum.part B Q, q x y = 0 := by
  intro x hx y hy
  have hl : DirectSum.part A P ≤ LinearMap.ker (q.flip y) := by
    refine DirectSum.part_le fun u hu z hz => ?_
    have hr : DirectSum.part B Q ≤ LinearMap.ker (q z) :=
      DirectSum.part_le fun v hv => fun w hw => h u hu v hv z hz w hw
    exact hr hy
  exact hl hx

variable {K : Type} [Field K] (s : K →+* ℂ)

/-- Compute the scalar on the Tate line without introducing frames or period coordinates. -/
theorem deligneGauge_chi (a : (ℤ × ℤ) →+ ℤ) :
    (deligneGauge s a).chi = (2 : ℂ) ^ a (1, 1) := by
  let e := Gm.hbEquiv (Sp.pt s) ℂ
  have hn : e.symm 1 ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr one_ne_zero
  apply smul_left_injective ℂ hn
  dsimp only
  rw [← BaseGauge.actB_Gm, deligneGauge_actB s a _ _ (1, 1) _ (by
    rw [gm_piece_top s]
    exact Submodule.mem_top)]

variable {U D X : SchFT K} {b : D ⟶ X} {j : U ⟶ X} {d : ℕ} {r m : ℤ}
    (p : SFT.PDPair b j d) (h : r + m = 2 * (d : ℤ))

local notation "pt" => Sp.pt s

include p

private theorem pairing_degree (a : (ℤ × ℤ) →+ ℤ)
    {u v : ℤ × ℤ} {x : (single U).HB pt ℂ r} {y : (pair b).HB pt ℂ m}
    (hx : x ∈ delignePiece ((single U).W s ℂ r) ((single U).F s r) ((single U).barF s r) u)
    (hy : y ∈ delignePiece ((pair b).W s ℂ m) ((pair b).F s m) ((pair b).barF s m) v)
    (hne : dualPairB pt ℂ b j d h x y ≠ 0) :
    a u + a v = a (1,1) * (d : ℤ) := by
  let g := deligneGauge s a
  have hc : g.chi ≠ 0 := by
    rw [deligneGauge_chi]
    exact zpow_ne_zero _ (by norm_num)
  have eq := (g.pd_of_diagonalB p (pow_ne_zero d hc) (g.actB_diagonalB p) h).2.2 x y
  rw [deligneGauge_actB s a _ _ u _ hx, deligneGauge_actB s a _ _ v _ hy,
    deligneGauge_chi, map_smul (dualPairB pt ℂ b j d h), LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc] at eq
  apply two_zpow_inj
  dsimp only
  rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_mul, zpow_natCast]
  exact mul_right_cancel₀ hne eq

/-- Orthogonality for the two indices of the canonical Deligne splitting. -/
theorem dualPairB_complementary
    {u v : ℤ × ℤ} {x : (single U).HB pt ℂ r} {y : (pair b).HB pt ℂ m}
    (hx : x ∈ delignePiece ((single U).W s ℂ r) ((single U).F s r) ((single U).barF s r) u)
    (hy : y ∈ delignePiece ((pair b).W s ℂ m) ((pair b).F s m) ((pair b).barF s m) v)
    (hne : dualPairB pt ℂ b j d h x y ≠ 0) :
    u.1 + v.1 = d ∧ u.2 + v.2 = d := by
  constructor
  · simpa using pairing_degree s p h (AddMonoidHom.fst ℤ ℤ) hx hy hne
  · simpa using pairing_degree s p h (AddMonoidHom.snd ℤ ℤ) hx hy hne

theorem dualPairB_weight_zero (i k : ℤ) (hik : i + k < 2 * (d : ℤ)) :
    ∀ x ∈ (single U).W s ℂ r i, ∀ y ∈ (pair b).W s ℂ m k,
      dualPairB pt ℂ b j d h x y = 0 := by
  rw [((single U).isOpposed s r).W_eq_part, ((pair b).isOpposed s m).W_eq_part]
  refine vanish_on_parts _ fun u hu v hv x hx y hy => ?_
  by_contra hn
  obtain ⟨huv, hvu⟩ := dualPairB_complementary s p h hx hy hn
  omega

theorem dualPairB_hodge_zero (i k : ℤ) (hik : (d : ℤ) < i + k) :
    ∀ x ∈ (single U).F s r i, ∀ y ∈ (pair b).F s m k,
      dualPairB pt ℂ b j d h x y = 0 := by
  rw [((single U).isOpposed s r).F_eq_part, ((pair b).isOpposed s m).F_eq_part]
  refine vanish_on_parts _ fun u hu v hv x hx y hy => ?_
  by_contra hn
  have := (dualPairB_complementary s p h hx hy hn).1
  omega

end StackMHS.Betti
