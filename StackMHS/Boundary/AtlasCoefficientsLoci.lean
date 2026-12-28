module

public import StackMHS.Boundary.OrderedRepeats
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A clopen partition by the first repeated pair

A tuple is either distinct or belongs to a unique piece indexed by the
lexicographically first pair of equal branches with different labels.
This partition commutes with every Cartesian change of chart. Some pieces
can be empty, which allows one fixed index set throughout the atlas.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped Function

universe u

namespace StackMHS.Boundary

/-- Ordered pairs of unequal labels in an n-tuple. -/
abbrev NCAtlas.PairIndex (n : ℕ) := {ij : Fin n × Fin n // ij.1 ≠ ij.2}

namespace Ordered

open NCAtlas

variable {B X B' X' : Scheme.{u}} (ν : B ⟶ X) [Unramified ν] {n : ℕ}

/-- The partial diagonal for a pair of labels. -/
abbrev diagonalSet (d : PairIndex n) : Set (fibrePower ν n) :=
  repeatOpen ν d.val.1 d.val.2

theorem diagonalSet_baseChange {ν : B ⟶ X} [Unramified ν]
    {μ : B' ⟶ X'} [Unramified μ] {b : B ⟶ B'} {a : X ⟶ X'}
    (h : IsPullback ν b a μ) (d : PairIndex n) :
    diagonalSet ν d = (fibrePowerBaseChangeMap h n) ⁻¹' diagonalSet μ d := by
  change (fibrePowerPair ν n d.val.1 d.val.2).base ⁻¹'
      Set.range (pullback.diagonal ν).base =
    (fibrePowerBaseChangeMap h n).base ⁻¹'
      ((fibrePowerPair μ n d.val.1 d.val.2).base ⁻¹' Set.range (pullback.diagonal μ).base)
  rw [range_diagonal_baseChange h, ← preimage_base_comp, ← preimage_base_comp,
    fibrePowerBaseChangeMap_comp_pair]

/-- The distinct locus and the first-repeat pieces. -/
def pieceSet (n : ℕ) : Option (PairIndex n) → Set (fibrePower ν n)
  | none => fibrePowerDistinctLocus ν n
  | some d => diagonalSet ν d ∩
      ⋂ e : {e : PairIndex n // toLex e.val < toLex d.val}, (diagonalSet ν e.val)ᶜ

theorem mem_pieceSet_some (d : PairIndex n) (x : fibrePower ν n) :
    x ∈ pieceSet ν n (some d) ↔
      x ∈ diagonalSet ν d ∧ ∀ e : PairIndex n, toLex e.val < toLex d.val → x ∉ diagonalSet ν e := by
  simp only [pieceSet, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff, Subtype.forall]

theorem pieceSet_baseChange {ν : B ⟶ X} [Unramified ν]
    {μ : B' ⟶ X'} [Unramified μ] {b : B ⟶ B'} {a : X ⟶ X'}
    (h : IsPullback ν b a μ) (n : ℕ) (d : Option (PairIndex n)) :
    pieceSet ν n d = (fibrePowerBaseChangeMap h n) ⁻¹' pieceSet μ n d := by
  cases d with
  | none => exact fibrePowerDistinctLocus_eq_preimage h n
  | some d =>
    ext x
    simp only [Set.mem_preimage, mem_pieceSet_some, diagonalSet_baseChange h]

theorem pieceSet_disjoint (n : ℕ) : Pairwise (Disjoint on pieceSet ν n) := by
  intro d e h
  apply Set.disjoint_left.mpr
  intro x hd he
  cases d with
  | none =>
    cases e with
    | none => exact h rfl
    | some e => exact hd _ _ e.property ((mem_pieceSet_some ν e x).mp he).1
  | some d =>
    obtain ⟨hd, hd'⟩ := (mem_pieceSet_some ν d x).mp hd
    cases e with
    | none => exact he _ _ d.property hd
    | some e =>
      obtain ⟨he, he'⟩ := (mem_pieceSet_some ν e x).mp he
      rcases lt_trichotomy (toLex d.val) (toLex e.val) with hlt | heq | hgt
      · exact he' d hlt hd
      · exact h (congrArg some (Subtype.ext (toLex.injective heq)))
      · exact hd' e hgt he

theorem exists_mem_pieceSet (n : ℕ) (x : fibrePower ν n) :
    ∃ d, x ∈ pieceSet ν n d := by
  by_cases hx : x ∈ fibrePowerDistinctLocus ν n
  · exact ⟨none, hx⟩
  unfold fibrePowerDistinctLocus at hx
  simp only [Set.mem_ofPred_eq, not_forall, not_not] at hx
  obtain ⟨i, j, hij, hx⟩ := hx
  let s : Set (PairIndex n) := {d | x ∈ diagonalSet ν d}
  obtain ⟨d, hd, hmin⟩ := Set.exists_min_image s (fun d => toLex d.val) s.toFinite
    ⟨⟨(i, j), hij⟩, hx⟩
  exact ⟨some d, (mem_pieceSet_some ν d x).mpr ⟨hd, fun e he h => (hmin e h).not_gt he⟩⟩

variable [IsSeparated ν]

theorem diagonalSet_clopen (d : PairIndex n) : IsClopen (diagonalSet ν d) :=
  ⟨(pullback.diagonal ν).isClosedEmbedding.isClosed_range.preimage
    (fibrePowerPair ν n d.val.1 d.val.2).continuous, (repeatOpen ν d.val.1 d.val.2).isOpen⟩

theorem pieceSet_clopen (n : ℕ) (d : Option (PairIndex n)) :
    IsClopen (pieceSet ν n d) := by
  cases d with
  | none => exact isClopen_fibrePowerDistinctLocus ν n
  | some d =>
    exact (diagonalSet_clopen ν d).inter
      (isClopen_iInter_of_finite fun e => (diagonalSet_clopen ν e.val).compl)

end Ordered
end StackMHS.Boundary
