module

public import StackMHS.Hodge.Complexification
public import StackMHS.Hodge.Deligne.Tensor
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Rational mixed Hodge structures

Following Deligne, *Théorie de Hodge II*, §2.3, we work on an arbitrary
finite-dimensional rational vector space. For each n the filtrations induced
by F and its complex conjugate are n-opposed on the nth weight-graded piece.
The weight filtration itself is rational. Its finiteness and monotonicity
descend from the opposition predicate by faithful flatness.

This coordinate-free interface uses the opposition predicate ported from OpenAI,
`lean/OAI/NumberTheory/Transcendence/Groups/Hodge/OpposedDefs.lean` at
`25d68c071b4859f800ddbe07a3d51f37830104d2` (Apache 2.0). Compare the
coordinate model and Hodge character convention in the adjacent `Defs.lean`.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open OAI.NumberTheory.Transcendence.Groups

namespace StackMHS

/-- A rational mixed Hodge structure with finite increasing weight filtration
and finite decreasing Hodge filtration. -/
@[ext]
structure MHS (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] where
  /-- Rational weight filtration. -/
  W : ℤ → Submodule ℚ V
  /-- Hodge filtration on the complexification. -/
  F : ℤ → Submodule ℂ (ℂ ⊗[ℚ] V)
  /-- Opposition on all weight-graded pieces, including the filtration axioms. -/
  opposed : IsOpposed (fun n => (W n).baseChange ℂ) F (fun p => conjSub (F p))

namespace MHS

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable (M : MHS V)

/-- The complexified weight filtration. -/
abbrev Wℂ (n : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] V) := (M.W n).baseChange ℂ

/-- The conjugate Hodge filtration. -/
abbrev G (p : ℤ) : Submodule ℂ (ℂ ⊗[ℚ] V) := conjSub (M.F p)

theorem monoW : Monotone M.W := by
  intro i j hij
  exact (Submodule.baseChange_le_iff (A := ℂ)).mp (M.opposed.monoW hij)

theorem botW : ∃ n, M.W n = ⊥ := by
  obtain ⟨n, hn⟩ := M.opposed.botW
  exact ⟨n, Submodule.baseChange_injective (A := ℂ)
    (hn.trans (Submodule.baseChange_bot ℂ).symm)⟩

theorem topW : ∃ n, M.W n = ⊤ := by
  obtain ⟨n, hn⟩ := M.opposed.topW
  exact ⟨n, Submodule.baseChange_injective (A := ℂ)
    (hn.trans (Submodule.baseChange_top ℂ).symm)⟩

theorem antiF : Antitone M.F := M.opposed.antiF

theorem botF : ∃ p, M.F p = ⊥ := M.opposed.botF

theorem topF : ∃ p, M.F p = ⊤ := M.opposed.topF

theorem antiG : Antitone M.G := M.opposed.antiG

theorem botG : ∃ q, M.G q = ⊥ := M.opposed.botG

theorem topG : ∃ q, M.G q = ⊤ := M.opposed.topG

/-- A pure structure of the single Hodge type (−m,−m) on any rational space. -/
def tateSpace (V : Type*) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (m : ℤ) : MHS V where
  W n := if -2 * m ≤ n then ⊤ else ⊥
  F p := if p ≤ -m then ⊤ else ⊥
  opposed := by
    simp only [apply_ite, Submodule.baseChange_top, Submodule.baseChange_bot,
      OrderIso.map_top, OrderIso.map_bot]
    have h := isOpposed_step (ℂ ⊗[ℚ] V) (-m) (-m)
    rw [show -m + -m = -2 * m by omega] at h
    exact h

/-- The rational Tate structure ℚ(m), pure of type (−m,−m) and weight −2m.
The underlying space is ℚ, without choosing a period comparison. -/
def tate (m : ℤ) : MHS ℚ := tateSpace ℚ m

@[simp] theorem tate_W (m n : ℤ) :
    (tate m).W n = if -2 * m ≤ n then ⊤ else ⊥ := rfl

@[simp] theorem tate_F (m p : ℤ) :
    (tate m).F p = if p ≤ -m then ⊤ else ⊥ := rfl

@[simp] theorem tate_G (m q : ℤ) :
    (tate m).G q = if q ≤ -m then ⊤ else ⊥ := by
  simp [G, apply_ite]

/-- Both filtrations of ℚ(0) change at zero. -/
theorem tate_zero_steps :
    (tate 0).W (-1) = ⊥ ∧ (tate 0).W 0 = ⊤ ∧
    (tate 0).F 0 = ⊤ ∧ (tate 0).F 1 = ⊥ := by simp

/-- ℚ(−1) has weight two and Hodge type (1,1). -/
theorem tate_neg_one_steps :
    (tate (-1)).W 1 = ⊥ ∧ (tate (-1)).W 2 = ⊤ ∧
    (tate (-1)).F 1 = ⊤ ∧ (tate (-1)).F 2 = ⊥ := by simp

end MHS

end StackMHS
