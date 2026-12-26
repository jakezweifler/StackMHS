module

public import StackMHS.Weights.FiniteTransfer
public import StackMHS.Weights.ConvergenceCellSimplicialEdge

/-!
# Stable cohomology as the equalizer of two face pullbacks

For the simplicial schemes contracted by proper étale transfers, the
edge homomorphism is injective and realizes a concrete equalizer in
all integral cohomological degrees. This version on vector spaces
works at any analytic point and for every stable truncation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialCell StackMHS.Weights.SimplicialTower
open StackMHS.Betti.FiniteTransfer
open scoped Simplicial

namespace StackMHS.Weights.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) (Y : SimplicialObject (SFT S))

/-- The first stage is canonically the cohomology of the vertex scheme. -/
def first (i : ℤ) : stage s Y 1 i ≃ₗ[ℚ] column s Y 0 i :=
  Cell.pullBIso s ℚ i (zeroIso Y) ≪≫ₗ Cell.singleB s ℚ i _

theorem first_symm (i : ℤ) (x : column s Y 0 i) :
    (first s Y i).symm x = push s Y 0 i
      (intervalEquiv s Y 0 (show ((0 : ℕ) : ℤ) + i = i by omega) x) :=
  (inCone_pieceProjection_zero (via (SFT.anFunctor s) ℚ) Y ((Cell.singleB s ℚ i _).symm x)).symm

/-- Pullback along d₀ minus pullback along d₁. -/
abbrev difference (i : ℤ) : column s Y 0 i →ₗ[ℚ] column s Y 1 i :=
  pullH ℚ ((Y.δ 0).an s) i - pullH ℚ ((Y.δ 1).an s) i

theorem difference_apply (i : ℤ) (x : column s Y 0 i) :
    difference s Y i x = differential s Y 0 i x := by
  change pullH ℚ ((Y.δ (0 : Fin 2)).an s) i x - pullH ℚ ((Y.δ (1 : Fin 2)).an s) i x =
    ∑ j : Fin 2, (-1 : ℤ)^j.val • pullH ℚ ((Y.δ j).an s) i x
  simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul,
    Fin.val_one, pow_one, neg_one_smul, sub_eq_add_neg]

theorem delta_first_eq_zero_iff (i : ℤ) (x : column s Y 0 i) :
    delta s Y 1 rfl ((first s Y i).symm x) = 0 ↔ difference s Y i x = 0 := by
  rw [first_symm, connecting, EmbeddingLike.map_eq_zero_iff, difference_apply]

/-- Restriction from the simplicial truncation to the actual cohomology
of the vertex scheme. -/
abbrev vertex (n : ℕ) (i : ℤ) : stage s Y (n+1) i →ₗ[ℚ] column s Y 0 i :=
  (first s Y i).toLinearMap.comp (edge s Y n i)

variable {Y} (hY : Cartesian Y)

include hY

theorem vertex_injective {n : ℕ} {i : ℤ} (hi : i < (n : ℤ)) :
    Function.Injective (vertex s Y n i) :=
  (first s Y i).injective.comp (edge_injective s hY hi)

theorem vertex_exact {n : ℕ} {i : ℤ} (hi : i < (n : ℤ)) :
    Function.Exact (vertex s Y n i) (difference s Y i) := by
  intro x
  rw [← delta_first_eq_zero_iff, edge_exact s hY hi]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, (first s Y i).eq_symm_apply.mp hy⟩,
    fun ⟨y, hy⟩ => ⟨y, (first s Y i).eq_symm_apply.mpr hy⟩⟩

end StackMHS.Weights.FiniteTransfer
