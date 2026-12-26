module

public import StackMHS.Hodge.Complexification
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Reflecting strictness along rational complexification

The map on subspaces induced by ℚ → ℂ reflects inclusions by faithful flatness.
For the difficult inclusion we only need that base change is monotone on both
factors of an intersection. No rational splitting is chosen.
-/

public section

namespace StackMHS

variable {V V' : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V']

theorem baseChange_range (f : V →ₗ[ℚ] V') :
    (LinearMap.range f).baseChange ℂ = LinearMap.range (f.baseChange ℂ) := by
  rw [LinearMap.range_eq_map, baseChange_map, Submodule.baseChange_top, Submodule.map_top]

/-- Strictness at a single step descends from the complexification.
There is no finiteness assumption and no separate preservation hypothesis. -/
theorem strict_of_complexification (f : V →ₗ[ℚ] V') (P : Submodule ℚ V) (Q : Submodule ℚ V')
    (h : (P.baseChange ℂ).map (f.baseChange ℂ) = LinearMap.range (f.baseChange ℂ) ⊓ Q.baseChange ℂ) :
    P.map f = LinearMap.range f ⊓ Q := by
  refine le_antisymm (le_inf LinearMap.map_le_range ?_) ?_
  · apply (Submodule.baseChange_le_iff (A := ℂ)).mp
    rw [baseChange_map, h]
    exact inf_le_right
  · apply (Submodule.baseChange_le_iff (A := ℂ)).mp
    rw [baseChange_map, h, ← baseChange_range]
    exact le_inf (Submodule.baseChange_mono ℂ inf_le_left)
      (Submodule.baseChange_mono ℂ inf_le_right)

end StackMHS
