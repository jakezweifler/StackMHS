/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/MixedTate/AV/XWeight.lean, AGp.gm_W_bot.
Use the rank-one argument for F¹, then identify the whole Deligne summand.
-/
module

public import StackMHS.Geometry.Deep.ProjectiveLine.GmHB
public import StackMHS.Hodge.Scheme
import StackMHS.Hodge.Deligne.WeightBounds

/-!
# The Tate character on the multiplicative group

The positive loop identifies H¹ with a line. Smoothness forces W₀ = 0.
If F¹ vanished, opposition would force W₀ to be the entire line. Hence
F¹ is the whole line, as is its conjugate, and the weight bound gives type (1,1).
-/

public section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell OAI.NumberTheory.Transcendence.Groups

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ)

theorem gm_hodge_top : (single (Gm K)).F s 1 1 = ⊤ := by
  let X := single (Gm K)
  let e := Gm.hbEquiv (Sp.pt s) ℂ
  have h0 : X.W s ℂ 1 0 = ⊥ := affine_W_bot s ℂ _ (by decide)
  by_cases hf : X.F s 1 1 = ⊥
  · have h : X.W s ℂ 1 0 = ⊤ :=
      (X.isOpposed s 1).W_top_of_FG_bot (q := 1) hf (by
        rw [barF, hf, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr
          (Function.LeftInverse.injective (X.barB_barB s 1))]) (by decide)
    have : Nontrivial (X.HB (Sp.pt s) ℂ 1) := e.symm.injective.nontrivial
    exact False.elim (bot_ne_top (h0.symm.trans h))
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  refine top_unique fun y _ => ?_
  have hne' := (map_ne_zero_iff _ e.injective).mpr hne
  exact (show (e y / e x) • x = y from e.injective (by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne'])) ▸ Submodule.smul_mem _ _ hx

theorem gm_piece_top :
    let X := single (Gm K)
    delignePiece (X.W s ℂ 1) (X.F s 1) (X.barF s 1) (1, 1) = ⊤ := by
  let X := single (Gm K)
  have hw : X.W s ℂ 1 (1+1) = ⊤ := X.W_top_of_amp s ℂ 1 _ 1 (fun _ => le_rfl) (by decide)
  have hf : X.F s 1 1 = ⊤ := gm_hodge_top s
  have hg : X.barF s 1 1 = ⊤ := by rw [barF, hf, Submodule.comap_top]
  refine top_unique (le_trans ?_ (inf_le_delignePiece _ _ _ (1,1)))
  exact le_inf (le_inf hw.ge hf.ge) hg.ge

end StackMHS.Betti
