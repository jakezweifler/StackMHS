module

public import StackMHS.Weights.FiniteTransferCells

/-!
# Restriction to the first stage of a simplicial scheme

A class on the first stage extends if its first obstruction vanishes.
At every later stage we can kill the obstruction by modifying the
previous lift by a relative class. Conversely a class which vanishes
at the first stage and extends one more step is already zero. Both
arguments use exactness of the positive columns between intervals.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialCell StackMHS.Weights.SimplicialTower
open StackMHS.Betti.FiniteTransfer
open scoped Simplicial

namespace StackMHS.Weights.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) (Y : SimplicialObject (SFT S))

/-- Restriction to the first stage, before identifying it with a single scheme. -/
abbrev edge (n : ℕ) (i : ℤ) : stage s Y (n+1) i →ₗ[ℚ] stage s Y 1 i :=
  Cell.pullB s ℚ i (inc Y (show 1 ≤ n+1 by omega))

@[simp] theorem edge_zero (i : ℤ) (x : stage s Y 1 i) : edge s Y 0 i x = x := by
  change Cell.pullS (SFT.anFunctor s) ℚ i (inc Y (le_refl 1)) x = x
  rw [inc_refl, Cell.pullS_id]
  rfl

theorem edge_succ (n : ℕ) (i : ℤ) (x : stage s Y (n+2) i) :
    edge s Y (n+1) i x = edge s Y n i (res s Y (n+1) i x) := by
  unfold edge res Cell.pullB
  rw [← Cell.pullS_comp_apply, inc_comp]

/-- At a stable level every class extends one step. -/
theorem delta_zero {n : ℕ} {i : ℤ} (hi : i < (n : ℤ)) (x : stage s Y (n+1) i) :
    delta s Y (n+1) (j := i + 1) rfl x = 0 := by
  apply ((res_delta_exact s Y (n+1) rfl) x).mpr
  exact (bijective_pull_H (via (SFT.anFunctor s) ℚ) Y (b := 0) (fun _ => isGE)
    (Nat.le_succ n) (a := i) (by omega)).surjective x

variable {Y} (hY : Cartesian Y)

include hY

/-- Extend a class one step after adjusting the lift at the previous level. -/
theorem adjust (p : ℕ) (i : ℤ) (x : stage s Y (p+2) i) :
    ∃ y, res s Y (p+1) i y = res s Y (p+1) i x ∧ delta s Y (p+2) rfl y = 0 := by
  let z := delta s Y (p+2) rfl x
  have hz : push s Y (p+2) (i+1) z = 0 :=
    (delta_push_exact s Y (p+2) rfl).apply_apply_eq_zero x
  obtain ⟨u, hu⟩ := interval_exact s hY (p+1) rfl rfl z (by rw [hz, map_zero])
  refine ⟨x - push s Y (p+1) i u, ?_, ?_⟩
  · rw [map_sub, (push_res_exact s Y (p+1) i).apply_apply_eq_zero, sub_zero]
  · rw [map_sub, hu]
    exact sub_self _

/-- The first obstruction is the only one to extending to any finite stage. -/
theorem extend (i : ℤ) (x : stage s Y 1 i) (hx : delta s Y 1 rfl x = 0) (n : ℕ) :
    ∃ y, edge s Y n i y = x ∧ delta s Y (n+1) rfl y = 0 := by
  induction n with
  | zero => exact ⟨x, edge_zero s Y i x, hx⟩
  | succ n ih =>
    obtain ⟨y, hy, hz⟩ := ih
    obtain ⟨z, hzy⟩ := (res_delta_exact s Y (n+1) rfl y).mp hz
    obtain ⟨u, hu, hv⟩ := adjust s hY n i z
    exact ⟨u, by rw [edge_succ, hu, hzy, hy], hv⟩

/-- The class of a lift at stage n+1 is determined by the first stage
as soon as it extends to stage n+2. -/
theorem eq_zero (n : ℕ) (i : ℤ) (x : stage s Y (n+1) i)
    (hx : edge s Y n i x = 0) (hd : delta s Y (n+1) rfl x = 0) : x = 0 := by
  induction n with
  | zero => rwa [edge_zero] at hx
  | succ n ih =>
    rw [edge_succ] at hx
    have hy := ih (res s Y (n+1) i x) hx
      ((res_delta_exact s Y (n+1) rfl).apply_apply_eq_zero x)
    obtain ⟨z, rfl⟩ := (push_res_exact s Y (n+1) i x).mp hy
    obtain ⟨u, hu⟩ := interval_exact s hY n (sub_add_cancel i 1) rfl z hd
    rw [← hu]
    exact (delta_push_exact s Y (n+1) (sub_add_cancel i 1)).apply_apply_eq_zero _

theorem edge_injective {n : ℕ} {i : ℤ} (hi : i < (n : ℤ)) :
    Function.Injective (edge s Y n i) :=
  (injective_iff_map_eq_zero _).mpr fun x hx =>
    eq_zero s hY n i x hx (delta_zero s Y hi x)

/-- The image of restriction at stabilization is the kernel of the
connecting map for the first two stages. -/
theorem edge_exact {n : ℕ} {i : ℤ} (hi : i < (n : ℤ)) :
    Function.Exact (edge s Y n i) (delta s Y 1 rfl) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy, _⟩ := extend s hY i x hx n
    exact ⟨y, hy⟩
  · rintro ⟨y, rfl⟩
    cases n with
    | zero => rw [edge_zero]; exact delta_zero s Y hi y
    | succ n =>
      clear hi
      induction n with
      | zero =>
        rw [edge_succ, edge_zero]
        exact (res_delta_exact s Y 1 rfl).apply_apply_eq_zero _
      | succ n ih =>
        rw [edge_succ]
        exact ih _

end StackMHS.Weights.FiniteTransfer
