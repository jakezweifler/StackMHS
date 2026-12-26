module

public import StackMHS.Weights.Purity

/-!
# Detecting low weights by high graded injections

If a filtered map is injective on every grade above k, the inverse image
of level k is level k. The only boundedness used is exhaustion of the
source. In particular, the kernel lies in level k, with equality if
the target has no such low weights. This is useful for restriction in
descent diagrams.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace StackMHS

namespace Filtered

variable {K U V : Type*} [Ring K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  {A : ℤ → Submodule K U} {B : ℤ → Submodule K V} {f : U →ₗ[K] V}

/-- Descend through the filtration one grade at a time, starting at a level
containing x. Neither strictness nor a finite-dimensionality bound is needed. -/
theorem comap_eq_of_graded_injective (hf : Preserves A B f) (hA : Monotone A)
    (hB : Monotone B) (he : ∀ x, ∃ i, x ∈ A i) (k : ℤ)
    (hi : ∀ i, k < i → Function.Injective (gradedMap hf i)) :
    (B k).comap f = A k := by
  refine le_antisymm ?_ (Submodule.map_le_iff_le_comap.mp (hf k))
  intro x hx
  change f x ∈ B k at hx
  have lower (i : ℤ) (hki : k ≤ i) (hxi : x ∈ A i) : x ∈ A k := by
    induction i, hki using Int.leInduction with
    | base => exact hxi
    | succ i hki ih =>
      let y : A (i + 1) := ⟨x, hxi⟩
      have hy : (previous A (i + 1)).mkQ y = 0 := by
        apply hi (i + 1) (by omega)
        rw [gradedMap_mk, map_zero, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hB (show k ≤ i + 1 - 1 by omega) hx
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
      change x ∈ A (i + 1 - 1) at hy
      exact ih (by simpa only [add_sub_cancel_right] using hy)
  obtain ⟨i, hi⟩ := he x
  exact lower (max k i) (le_max_left _ _) (hA (le_max_right _ _) hi)

end Filtered

namespace MHS.Hom

variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
  [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {M : MHS U} {N : MHS V} (f : Hom M N) (k : ℤ)
  (hi : ∀ i, k < i → Function.Injective (f.grWeightMap i))

include hi in
theorem comap_weight_of_grWeight_injective :
    (N.W k).comap f.toLinearMap = M.W k := by
  apply Filtered.comap_eq_of_graded_injective f.mapW M.monoW N.monoW _ k hi
  intro x
  obtain ⟨i, h⟩ := M.topW
  exact ⟨i, h.symm ▸ Submodule.mem_top⟩

include hi in
theorem ker_le_weight_of_grWeight_injective :
    LinearMap.ker f.toLinearMap ≤ M.W k := by
  rw [← f.comap_weight_of_grWeight_injective k hi, ← Submodule.comap_bot]
  exact Submodule.comap_mono bot_le

include hi in
theorem ker_eq_weight_of_grWeight_injective (hz : N.W k = ⊥) :
    LinearMap.ker f.toLinearMap = M.W k := by
  rw [← f.comap_weight_of_grWeight_injective k hi, hz, Submodule.comap_bot]

end MHS.Hom

namespace MHSCat

/-- To check exactness at a term with no low weights, it suffices to
check all the higher graded pieces. -/
theorem exact_of_grWeight_above (S : ShortComplex MHSCat) (k : ℤ)
    (hz : S.X₂.str.W k = ⊥) (he : ∀ i, k < i → (S.map (grWeight i)).Exact) : S.Exact := by
  apply (exact_iff_grWeight S).mpr
  intro i
  by_cases h : k < i
  · exact he i h
  apply ShortComplex.exact_of_isZero_X₂
  apply (isZero_grWeight_iff S.X₂ i).mpr
  have hb (j : ℤ) (hj : j ≤ k) : S.X₂.str.W j = ⊥ :=
    bot_unique ((S.X₂.str.monoW hj).trans hz.le)
  rw [hb i (by omega), hb (i - 1) (by omega)]

end MHSCat

end StackMHS
