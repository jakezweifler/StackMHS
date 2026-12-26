module

public import StackMHS.Betti.FiniteTransferRow
public import StackMHS.Betti.Singular.Wrapper
public import StackMHS.Weights.SpectralObjectCellSimplicialDifferential

/-!
# Exactness for the successive cohomology groups of truncations

Transport the positive-column contraction to the actual intervals of
the simplicial tower, using the comparison with the shifted singleton.
The differential between intervals is boundary after projection.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent.SimplicialCell StackMHS.Weights.SimplicialTower
open StackMHS.Betti.FiniteTransfer
open scoped Simplicial

namespace StackMHS.Weights.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) (Y : SimplicialObject (SFT S))
    {i j k q : ℤ}

/-- Betti cohomology of the truncation consisting of p columns. -/
abbrev stage (p : ℕ) (i : ℤ) := (partialCell Y p).HB s ℚ i

/-- The group contributed by the p-th column. -/
abbrev interval (p : ℕ) (i : ℤ) := (piece Y p).HB s ℚ i

abbrev res (p : ℕ) (i : ℤ) : stage s Y (p+1) i →ₗ[ℚ] stage s Y p i :=
  Cell.pullB s ℚ i (inc Y (Nat.le_succ p))

abbrev push (p : ℕ) (i : ℤ) : interval s Y p i →ₗ[ℚ] stage s Y (p+1) i :=
  Cell.pullB s ℚ i (Cell.inCone (inc Y (Nat.le_succ p)))

abbrev delta (p : ℕ) (e : i + 1 = j) : stage s Y p i →ₗ[ℚ] interval s Y p j :=
  Cell.δB s ℚ (inc Y (Nat.le_succ p)) e

theorem delta_push_exact (p : ℕ) (e : i + 1 = j) :
    Function.Exact (delta s Y p e) (push s Y p j) :=
  Cell.exact_δS_pullS (SFT.anFunctor s) ℚ _ _

theorem push_res_exact (p : ℕ) (i : ℤ) :
    Function.Exact (push s Y p i) (res s Y p i) :=
  Cell.exact_pullS_pullS (SFT.anFunctor s) ℚ _ _

theorem res_delta_exact (p : ℕ) (e : i + 1 = j) :
    Function.Exact (res s Y p i) (delta s Y p e) :=
  Cell.exact_pullS_δS (SFT.anFunctor s) ℚ _ _

/-- Comparison of ordinary cohomology and the relative group of two
adjacent truncations. -/
def intervalEquiv (p : ℕ) (h : (p : ℤ) + q = i) :
    column s Y p q ≃ₗ[ℚ] interval s Y p i :=
  (Cell.singleB s ℚ q (Y _⦋p⦌)).symm ≪≫ₗ
    ((Cell.single (Y _⦋p⦌)).shiftB s ℚ h).symm ≪≫ₗ
    LinearEquiv.ofBijective (Cell.pullB s ℚ i (pieceProjection Y p))
      (qiso_pieceProjection (via (SFT.anFunctor s) ℚ) Y p i)

theorem single_boundary (p : ℕ) (q : ℤ) (x : (Cell.single (Y _⦋p⦌)).HB s ℚ q) :
    Cell.singleB s ℚ q _ (Cell.pullB s ℚ q (Cell.singleZ (boundary Y (p+1) p)) x) =
      differential s Y p q (Cell.singleB s ℚ q _ x) := by
  let P := via (SFT.anFunctor s) ℚ
  let ev : (Cell.single (Y _⦋p+1⦌) ⟶ Cell.single (Y _⦋p⦌)) →+
      (Cell.single (Y _⦋p+1⦌)).HB s ℚ q :=
    ⟨⟨fun f => (Cell.pull P f).H q x, by simp⟩, fun _ _ => by simp⟩
  change Cell.singleB s ℚ q _ (ev _) = _
  rw [boundary_succ, Cell.singleZ_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cell.singleZ_zsmul, map_zsmul, map_zsmul]
  exact congrArg ((-1 : ℤ)^i.val • ·) (Cell.singleB_pullB s ℚ q (Y.δ i) x)

theorem connecting (p : ℕ) (h : (p : ℤ) + q = i) (e : i + 1 = j)
    (x : column s Y p q) :
    delta s Y (p+1) e (push s Y p i (intervalEquiv s Y p h x)) =
      intervalEquiv s Y (p+1) (show ((p+1 : ℕ) : ℤ) + q = j by omega)
        (differential s Y p q x) := by
  let y := (Cell.singleB s ℚ q _).symm x
  have H := single_boundary s Y p q y
  rw [show Cell.singleB s ℚ q _ y = x from LinearEquiv.apply_symm_apply _ _] at H
  rw [← H]
  unfold intervalEquiv
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact connecting_piece (via (SFT.anFunctor s) ℚ) Y p h e y

variable {Y} (hY : Cartesian Y)

include hY in
/-- Exactness between the intervals, in every positive column and all
integer cohomological degrees. -/
theorem interval_exact (p : ℕ) (e : i + 1 = j) (e' : j + 1 = k)
    (x : interval s Y (p+1) j) (hx : delta s Y (p+2) e' (push s Y (p+1) j x) = 0) :
    ∃ y, delta s Y (p+1) e (push s Y p i y) = x := by
  let q := i - (p : ℤ)
  have h : (p : ℤ) + q = i := by dsimp [q]; omega
  have h' : ((p+1 : ℕ) : ℤ) + q = j := by omega
  obtain ⟨u, rfl⟩ := (intervalEquiv s Y (p+1) h').surjective x
  rw [connecting s Y (p+1) h' e', EmbeddingLike.map_eq_zero_iff] at hx
  obtain ⟨v, rfl⟩ := row_exact s hY p q u hx
  exact ⟨intervalEquiv s Y p h v, connecting s Y p h e v⟩

end StackMHS.Weights.FiniteTransfer
