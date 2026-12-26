module

public import StackMHS.Hodge.Cell
public import StackMHS.Hodge.Deligne.WeightBounds
public import StackMHS.Geometry.Compactification
public import StackMHS.Hodge.SchemeZero

/-!
# Bounds, purity and the normalization in degree zero

Apply the Leray calculation and the bounds on logarithmic forms to the
rational mixed Hodge structures. The input `Geo.Mixed` includes the
comparison of filtrations. Only the smooth quasi-projective lower bound
also uses the resolution theorem. Purity for smooth projective schemes does not by
itself give purity for arbitrary smooth proper stacks.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ)

/-- Every geometric cell has nonnegative weights. -/
theorem cellMHS_nonnegative (w : ℤ) (hw : w < 0) :
    (cellMHS X s i).W w = ⊥ :=
  X.W_bot_of_neg s ℚ i hw

theorem cellMHS_F_top (p : ℤ) (hp : p ≤ 0) : (cellMHS X s i).F p = ⊤ := by
  rw [cellMHS_F, X.F_eq_top s i hp, Submodule.comap_top]

theorem cellMHS_F_bot (p : ℤ) (h : ∀ a, i - X.deg a < p) :
    (cellMHS X s i).F p = ⊥ := by
  rw [cellMHS_F, X.F_eq_bot_of_lt s i h, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr (complexifyHB X (Sp.pt s) i).injective

/-- For cells supported in nonnegative degrees, weights in Hⁱ are at most 2i. -/
theorem cellMHS_weight_top (h : ∀ a, 0 ≤ X.deg a) (w : ℤ) (hw : 2 * i ≤ w) :
    (cellMHS X s i).W w = ⊤ :=
  X.W_top_of_amp s ℚ i w i (fun a => sub_le_self _ (h a)) hw

/-- Degree zero has type (0,0) for every nonnegatively supported cell. -/
theorem cellMHS_zero_eq (h : ∀ a, 0 ≤ X.deg a) :
    cellMHS X s 0 = MHS.tateSpace _ 0 := by
  apply MHS.ext
  · funext w
    by_cases hw : 0 ≤ w
    · rw [cellMHS_weight_top _ _ _ h w (by omega)]
      exact (ite_eq_left (show -2 * (0 : ℤ) ≤ w by omega)).symm
    · rw [cellMHS_nonnegative _ _ _ w (by omega)]
      exact (ite_eq_right (show ¬ -2 * (0 : ℤ) ≤ w by omega)).symm
  · funext p
    by_cases hp : p ≤ 0
    · rw [cellMHS_F_top _ _ _ p hp]
      exact (ite_eq_left (show p ≤ -(0 : ℤ) by omega)).symm
    · rw [cellMHS_F_bot _ _ _ p (fun a => by have := h a; omega)]
      exact (ite_eq_right (show ¬ p ≤ -(0 : ℤ) by omega)).symm

variable (A : SchFT K)

/-- A single scheme viewed as a cell, functorially in the scheme. -/
def schemeFunctor : (SchFT K)ᵒᵖ ⥤ MHSCat.{0} :=
  (Cell.singleFunctor (SchFT K)).op ⋙ cellFunctor s i

/-- Agreement with the independent H⁰ construction via path components. -/
theorem scheme_zero_eq :
    cellMHS (Cell.single A) s 0 = singleH0 (Sp.pt s) A :=
  cellMHS_zero_eq _ _ (fun _ => le_rfl)

/-- The two weight bounds for a smooth projective variety coincide. -/
theorem smoothProjective_pure [Smooth A.π] [IsProjective A.π] :
    (cellMHS (Cell.single A) s i).IsPure i where
  below _ h := Cell.projective_W_bot s ℚ A h
  above _ h := Cell.projective_W_top s ℚ A h

/-- A smooth quasi-projective scheme has weights at least the cohomological degree. -/
theorem smoothQuasiProjective_lower [Smooth A.π] [IsQuasiProjective A.π]
    (w : ℤ) (hw : w < i) :
    (cellMHS (Cell.single A) s i).W w = ⊥ :=
  Cell.qp_W_bot s ℚ A hw

theorem scheme_upper (w : ℤ) (hw : 2 * i ≤ w) :
    (cellMHS (Cell.single A) s i).W w = ⊤ :=
  cellMHS_weight_top _ _ _ (fun _ => le_rfl) w hw

end StackMHS.Betti
