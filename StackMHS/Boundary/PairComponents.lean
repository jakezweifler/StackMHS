module

public import StackMHS.Boundary.PairComparison

/-!
# Counting components for a smooth pair

For connected X, the dimension of weight zero of H¹(X,D) is the number
of components of D minus one, truncated at zero for the empty divisor.
In relative degree zero the empty divisor contributes the rational line.
A perfect pairing gives the corresponding dimensions of the top pieces
for the actual complement.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti Module

namespace StackMHS.Boundary.SmoothPair

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) {D X : SchFT K} (u : D ⟶ X)

/-- Degree-zero Betti number of the analytic fiber. -/
theorem h0_finrank (A : SchFT K) :
    finrank ℚ (cohom ℚ (A.pt (Sp.pt s)) 0) = Nat.card (ZerothHomotopy (A.pt (Sp.pt s))) := by
  let := Fintype.ofFinite (ZerothHomotopy (A.pt (Sp.pt s)))
  rw [(valueLinearEquiv (X := A.pt (Sp.pt s)) (R := ℚ) (A := ℚ)).finrank_eq,
    finrank_pi, Nat.card_eq_fintype_card]

/-- Constant classes are detected by any nonempty boundary. -/
theorem pullH_injective [PathConnectedSpace (X.pt (Sp.pt s))] [Nonempty (D.pt (Sp.pt s))] :
    Function.Injective (pullH ℚ (u.an (Sp.pt s)) 0) := by
  intro a b hab
  obtain ⟨x⟩ := ‹Nonempty (D.pt (Sp.pt s))›
  have h := congrArg (value x) hab
  rw [pullH_apply, pullH_apply, value_pull, value_pull] at h
  exact (constClass_value _ a).symm.trans ((congrArg (constClass _) h).trans (constClass_value _ b))

variable [Geo.Mixed]

/-- For a connected ambient scheme and a nonempty boundary the relative
degree-zero weight vanishes. -/
theorem zero_bot [PathConnectedSpace (X.pt (Sp.pt s))] [Nonempty (D.pt (Sp.pt s))] :
    (relativeMHS s 0 u).W 0 = ⊥ := by
  apply bot_unique
  intro x hx
  apply projection_injective s u
  rw [map_zero]
  apply pullH_injective s u
  rw [map_zero]
  exact (relative_exact s 0 u rfl).1.apply_apply_eq_zero x

/-- If D is empty, relative degree zero recovers all of H⁰ of X. -/
def zeroEmptyEquiv [IsEmpty (D.pt (Sp.pt s))] :
    (relativeMHS s 0 u).W 0 ≃ₗ[ℚ] cohom ℚ (X.pt (Sp.pt s)) 0 := by
  have h : LinearMap.ker (pullH ℚ (u.an (Sp.pt s)) 0) = ⊤ :=
    top_unique fun a _ => LinearMap.mem_ker.mpr (value_ext fun x => isEmptyElim x)
  exact (zeroEquiv s u).trans (LinearEquiv.ofTop _ h)

variable [Smooth X.π] [IsQuasiProjective X.π]

/-- The dimension formula allowing a disconnected ambient scheme. -/
theorem component_balance :
    finrank ℚ ((relativeMHS s 1 u).W 0) + Nat.card (ZerothHomotopy (X.pt (Sp.pt s))) =
      Nat.card (ZerothHomotopy (D.pt (Sp.pt s))) + finrank ℚ ((relativeMHS s 0 u).W 0) := by
  let f := pullH ℚ (u.an (Sp.pt s)) 0
  rw [← (oneEquiv s u).finrank_eq, (zeroEquiv s u).finrank_eq,
    ← h0_finrank, ← h0_finrank, ← f.finrank_range_add_finrank_ker, ← add_assoc,
    Submodule.finrank_quotient_add_finrank]

variable [PathConnectedSpace (X.pt (Sp.pt s))]

/-- The usual component count includes the empty case via natural subtraction. -/
theorem one_finrank :
    finrank ℚ ((relativeMHS s 1 u).W 0) = Nat.card (ZerothHomotopy (D.pt (Sp.pt s))) - 1 := by
  have hx : Nat.card (ZerothHomotopy (X.pt (Sp.pt s))) = 1 := by
    rw [← h0_finrank, ← (constEquiv _ ℚ ℚ).finrank_eq, finrank_self]
  have h := component_balance s u
  rw [hx] at h
  rcases isEmpty_or_nonempty (D.pt (Sp.pt s)) with he | he
  · have h₀ := (zeroEmptyEquiv s u).finrank_eq
    rw [h0_finrank, hx] at h₀
    have hd : IsEmpty (ZerothHomotopy (D.pt (Sp.pt s))) := by
      constructor
      intro c
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
      exact isEmptyElim x
    rw [Nat.card_of_isEmpty] at h ⊢
    omega
  · rw [zero_bot, finrank_bot] at h
    omega

variable [IsClosedImmersion u.hom] (d : ℕ)

/-- In degree 2d−1 the dimension of the top piece is the number of boundary
components minus one, with the empty case truncated to zero. -/
theorem topWeight_finrank_one
    (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - 1) (complement u)).tensor
      (relativeMHS s 1 u)) (MHS.tate (-(d : ℤ))))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    finrank ℚ (Filtered.Graded (singularMHS s (2 * (d : ℤ) - 1) (complement u)).W
      (2 * (d : ℤ))) = Nat.card (ZerothHomotopy (D.pt (Sp.pt s))) - 1 := by
  rw [(MHS.topWeightEquiv p hp (nonnegative s u 1 (-1) (by decide))).finrank_eq,
    Subspace.dual_finrank_eq, one_finrank]

omit [Smooth X.π] [IsQuasiProjective X.π] in
/-- For empty boundary the top piece in degree 2d is one-dimensional. -/
theorem topWeight_finrank_empty [IsEmpty (D.pt (Sp.pt s))]
    (p : MHS.Hom ((singularMHS s (2 * (d : ℤ)) (complement u)).tensor
      (relativeMHS s 0 u)) (MHS.tate (-(d : ℤ))))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    finrank ℚ (Filtered.Graded (singularMHS s (2 * (d : ℤ)) (complement u)).W
      (2 * (d : ℤ))) = 1 := by
  rw [(MHS.topWeightEquiv p hp (nonnegative s u 0 (-1) (by decide))).finrank_eq,
    Subspace.dual_finrank_eq, (zeroEmptyEquiv s u).finrank_eq,
    ← (constEquiv _ ℚ ℚ).finrank_eq, finrank_self]

omit [Smooth X.π] [IsQuasiProjective X.π] in
/-- For nonempty boundary this top piece vanishes. -/
theorem topWeight_finrank_nonempty [Nonempty (D.pt (Sp.pt s))]
    (p : MHS.Hom ((singularMHS s (2 * (d : ℤ)) (complement u)).tensor
      (relativeMHS s 0 u)) (MHS.tate (-(d : ℤ))))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    finrank ℚ (Filtered.Graded (singularMHS s (2 * (d : ℤ)) (complement u)).W
      (2 * (d : ℤ))) = 0 := by
  rw [(MHS.topWeightEquiv p hp (nonnegative s u 0 (-1) (by decide))).finrank_eq,
    Subspace.dual_finrank_eq, zero_bot, finrank_bot]

end StackMHS.Boundary.SmoothPair
