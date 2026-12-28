module

public import StackMHS.Weights.ConvergenceBottom

/-!
# Bottom row in a finite range

A truncation of an inner simplicial direction can create extra cohomology
in its last degree. In order to compute the weight-zero part of the abutment
in degree n, only total degrees n and n−1 matter above the bottom row.
This version of the bottom-row argument leaves all other rows unrestricted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace StackMHS.Weights

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {E E' : CohomologicalSpectralSequenceNat C 1} {n : ℕ}

/-- Only the diagonal through the target and the preceding diagonal. -/
abbrev KillsAboveBottom (E : CohomologicalSpectralSequenceNat C 1) (n : ℕ) : Prop :=
  ∀ p q : ℕ, 0 < q → p + q ≤ n → n ≤ p + q + 1 → IsZero (F.obj ((E.page 1).X (p, q)))

namespace KillsAboveBottom

variable (h : KillsAboveBottom F E n) (h' : KillsAboveBottom F E' n)

/-- The formula for the bidegree alone rules out outgoing higher differentials. -/
theorem outgoing (r : ℤ) (hr : 2 ≤ r) (i : ℕ × ℕ) : (E.page r).d (n, 0) i = 0 := by
  apply HomologicalComplex.shape
  intro hij
  have : (0 : ℤ) + (1 - r) = i.2 := hij.2
  omega

include h in
theorem incoming (r : ℤ) (hr : 2 ≤ r) (i : ℕ × ℕ) :
    ((mapPages F E).page r).d i (n, 0) = 0 := by
  by_cases hij : (ComplexShape.spectralSequenceNat (r, 1 - r)).Rel i (n, 0)
  · have hp : (i.1 : ℤ) + r = n := hij.1
    have hq : (i.2 : ℤ) + (1 - r) = 0 := hij.2
    exact (isZero_page (mapPages F E) i (h i.1 i.2 (by omega) (by omega) (by omega))
      r).eq_of_src _ _
  · exact ((mapPages F E).page r).shape i _ hij

include h in
/-- The bidegree (n,0) is unchanged in the step from r to r+1. -/
def stepIso (r : ℤ) (hr : 2 ≤ r) :
    ((mapPages F E).page r).X (n, 0) ≅ ((mapPages F E).page (r + 1)).X (n, 0) :=
  (((mapPages F E).page r).iCyclesIso _ _ rfl (outgoing r hr _)).symm ≪≫
    ((mapPages F E).page r).isoHomologyπ _ _ rfl (incoming F h r hr _) ≪≫
      (mapPages F E).iso r (r + 1) (n, 0)

include h in
/-- Stabilization at the single term of interest. -/
def stableIso (r : ℤ) (hr : 2 ≤ r) :
    F.obj ((E.page 2).X (n, 0)) ≅ F.obj ((E.page r).X (n, 0)) :=
  Int.leInduction (motive := fun k hk =>
      F.obj ((E.page 2).X (n, 0)) ≅ F.obj ((E.page k).X (n, 0)))
    (Iso.refl _) (fun k hk e => e ≪≫ stepIso F h k hk) r hr

include h in
theorem other_zero (j : ℕ) (hj : j ≤ n) (hj' : j ≠ 0) :
    IsZero (F.obj (stableTerm E n j)) :=
  isZero_page (mapPages F E) (diagonal n j)
    (h (n - j) j (by omega) (by omega) (by omega)) (n + 2)

end KillsAboveBottom

namespace Abutment

variable {H : C} (A : Abutment E n H)

/-- The abutment computed from the bottom row with a finite range of vanishing. -/
def bottomIsoOfRange (h : KillsAboveBottom F E n) :
    F.obj ((E.page 1).homology (n, 0)) ≅ F.obj H :=
  F.mapIso (E.iso 1 2 (n, 0)) ≪≫
    KillsAboveBottom.stableIso F h (n + 2) (by omega) ≪≫
    A.extractIso F (Nat.zero_le n) (KillsAboveBottom.other_zero F h)

end Abutment

end StackMHS.Weights
