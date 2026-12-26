module

public import StackMHS.Betti.FiniteTransferScheme

/-!
# Contracting the rows of a simplicial scheme by transfer

The zeroth face has a section and therefore a split pullback in singular
cohomology whenever it is proper étale. If all later face squares are
cartesian, the splitting is a contracting homotopy in positive columns.
Both properties hold for the nerve of a proper étale source groupoid.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence.Betti
open scoped Simplicial

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) (Y : SimplicialObject (SFT S))

/-- Proper étale first faces and pullback squares with each later face. -/
structure Cartesian : Prop where
  proper (p : ℕ) : IsProper (Y.δ (0 : Fin (p+2))).hom
  etale (p : ℕ) : Etale (Y.δ (0 : Fin (p+2))).hom
  cartesian {p : ℕ} (i : Fin (p+2)) : IsPullback (Y.δ i.succ) (Y.δ 0) (Y.δ 0) (Y.δ i)

/-- Singular cohomology in one column of the row. -/
abbrev column (p : ℕ) (q : ℤ) := cohom ℚ ((Y _⦋p⦌).pt s) q

/-- The horizontal differential in vertical degree q. -/
def differential (p : ℕ) (q : ℤ) (x : column s Y p q) : column s Y (p+1) q :=
  ∑ i : Fin (p+2), (-1 : ℤ)^i.val • pullH ℚ ((Y.δ i).an s) q x

theorem surjective_first (p : ℕ) :
    Function.Surjective ((Y.δ (0 : Fin (p+2))).an s) := by
  intro x
  refine ⟨(Y.σ (0 : Fin (p+1))).an s x, ?_⟩
  change ((Y.δ (0 : Fin (p+2))).an s).comp ((Y.σ (0 : Fin (p+1))).an s) x = x
  rw [← SFT.comp_an, Y.δ_comp_σ_self' (i := (0 : Fin (p+1))) (j := 0) rfl, SFT.id_an]
  rfl

variable {Y} (hY : Cartesian Y)

/-- Average over lifts through the first face in degree p+1. -/
def homotopy (p : ℕ) (q : ℤ) : column s Y (p+1) q →ₗ[ℚ] column s Y p q :=
  have := hY.proper p
  have := hY.etale p
  transferH s (Y.δ 0) q

theorem homotopy_first (p : ℕ) (q : ℤ) (x : column s Y p q) :
    homotopy s hY p q (pullH ℚ ((Y.δ 0).an s) q x) = x := by
  have := hY.proper p
  have := hY.etale p
  exact (cover s (Y.δ 0)).transferH_pullH (surjective_first s Y p) x

theorem homotopy_succ {p : ℕ} (i : Fin (p+2)) (q : ℤ) (x : column s Y (p+1) q) :
    homotopy s hY (p+1) q (pullH ℚ ((Y.δ i.succ).an s) q x) =
      pullH ℚ ((Y.δ i).an s) q (homotopy s hY p q x) := by
  have := hY.proper p
  have := hY.etale p
  have := hY.proper (p+1)
  have := hY.etale (p+1)
  exact transferH_baseChange s (hY.cartesian i) x

theorem contraction (p : ℕ) (q : ℤ) (x : column s Y (p+1) q) :
    homotopy s hY (p+1) q (differential s Y (p+1) q x) =
      x - differential s Y p q (homotopy s hY p q x) := by
  unfold differential
  rw [Fin.sum_univ_succ, map_add, map_sum]
  simp only [Fin.val_zero, pow_zero, one_smul, homotopy_first, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, map_neg, map_zsmul, homotopy_succ, Finset.sum_neg_distrib,
    sub_eq_add_neg]

include hY in
theorem row_exact (p : ℕ) (q : ℤ) (x : column s Y (p+1) q)
    (hx : differential s Y (p+1) q x = 0) :
    ∃ y, differential s Y p q y = x := by
  have h := contraction s hY p q x
  rw [hx, map_zero] at h
  exact ⟨homotopy s hY p q x, (sub_eq_zero.mp h.symm).symm⟩

end StackMHS.Betti.FiniteTransfer
