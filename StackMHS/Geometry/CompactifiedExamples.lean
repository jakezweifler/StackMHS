module

public import StackMHS.Geometry.CompactifiedPair
public import StackMHS.Geometry.Compactification
public import Mathlib.CategoryTheory.Filtered.Basic
import StackMHS.Geometry.Smooth.Reduced

/-!
# Existence and cofilteredness of compactifications

A proper scheme has the identity compactification. In characteristic zero
resolution gives a compactification of every smooth quasi-projective scheme.
The cofilteredness proof uses the explicit common refinement.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Compactification

variable {S : Scheme.{0}} (U : SFT S)

instance : IsCofilteredOrEmpty (Compactification U) where
  cone_objs A B := ⟨common A B, first A B, second A B, trivial⟩
  cone_maps {A _B} _ _ := ⟨A, 𝟙 A, Subsingleton.elim _ _⟩

def identity [IsProper U.π] : Compactification U where
  ambient := U
  j := 𝟙 U
  isOpen := (inferInstance : IsOpenImmersion (𝟙 U.X))
  dense := (inferInstance : IsSchemeTheoreticallyDominant (𝟙 U.X))

theorem identity_empty [IsProper U.π] : IsEmpty (identity U).boundary.X := by
  refine ⟨fun x => ?_⟩
  have hx : (identity U).inclusion.hom x ∈ Set.range (identity U).inclusion.hom := ⟨x, rfl⟩
  rw [range_inclusion] at hx
  exact hx ⟨_, rfl⟩

variable {K : Type} [Field K]

/-- Forget the labels on a smooth projective good pair. -/
def ofSNC (B : SNC K) [IsDominant B.j.hom] : Compactification B.U where
  ambient := B.bar
  j := B.j
  dense := by
    have := Smooth.isReduced B.bar.π
    exact IsSchemeTheoreticallyDominant.of_isDominant _

/-- A common source of compactifications in characteristic zero. -/
theorem exists_of_smooth [CharZero K] (X : SchFT K) [Smooth X.π] [IsQuasiProjective X.π] :
    Nonempty (Compactification X) := by
  obtain ⟨B, rfl, h⟩ := Geometry.denseCompactification X
  exact ⟨ofSNC B⟩

end StackMHS.Compactification
