module

public import StackMHS.Boundary.OrderedStalkComplex
public import StackMHS.Geometry.NCStrata

/-!
# Local exactness for a normal crossings divisor

At a geometric point of a locally Noetherian scheme the ordered distinct
branch spaces form the augmented complex of injections into the finite
set of lifts to the normalization of the divisor. On the divisor the
augmented alternating cochains are exact. Away from it there is precisely
the rational augmentation in degree zero.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Divisors

universe u

namespace StackMHS.Boundary.OrderedStalk

open Ordered

variable {X : Scheme.{u}} [IsLocallyNoetherian X] (D : X.IdealSheafData)
    (hD : IsNormalCrossingsDivisor D) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Sp Ω ⟶ X)

/-- The actual geometric stalk diagram attached to the normalization. -/
abbrev normalizationFibre : Branches.{u} := branches (normalizationToAmbient D) x

include hD

/-- There are finitely many lifts of the geometric point to the normalization. -/
theorem finite_normalization_labels : Finite (labels (normalizationToAmbient D) x) := by
  obtain ⟨hf, hu, _⟩ := NCStrata.normalization D hD
  have := isFinite_divisorNormalizationToAmbient D
  exact finite_labels _ _

/-- There is a lift if and only if the point belongs to the support of the divisor. -/
theorem normalization_labels_iff :
    Nonempty (labels (normalizationToAmbient D) x) ↔
      x (IsLocalRing.closedPoint Ω) ∈ D.support := by
  obtain ⟨hf, hu, hs⟩ := NCStrata.normalization D hD
  have := isFinite_divisorNormalizationToAmbient D
  rw [nonempty_labels_iff]
  change _ ↔ x (IsLocalRing.closedPoint Ω) ∈ (D.support : Set X)
  rw [← D.range_subschemeι]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨divisorNormalization D y, hy⟩
  · rintro ⟨z, hz⟩
    obtain ⟨y, rfl⟩ := (divisorNormalization D).surjective z
    exact ⟨y, hz⟩

omit [IsAlgClosed Ω] in
/-- Each stalk cell is an ordered list of distinct geometric lifts. -/
theorem normalization_injections (n : ℕ) :
    Function.Bijective (toEmbedding (normalizationToAmbient D) x (n := n)) := by
  have := (NCStrata.normalization D hD).2.1
  have := unramified_divisorNormalizationToAmbient D
  exact (embeddingEquiv (normalizationToAmbient D) x n).bijective

/-- A geometric stalk over the boundary is exact even at the ambient term. -/
theorem exact_of_mem (hx : x (IsLocalRing.closedPoint Ω) ∈ D.support) (n : ℕ) :
    (normalizationFibre D x).cochains.ExactAt n := by
  obtain ⟨b⟩ := (normalization_labels_iff D hD x).mpr hx
  have := (NCStrata.normalization D hD).2.1
  have := unramified_divisorNormalizationToAmbient D
  exact exact_of_label _ _ b n

/-- No nonempty tuple occurs off the divisor. -/
theorem empty_of_notMem (hx : x (IsLocalRing.closedPoint Ω) ∉ D.support) (n : ℕ) :
    IsEmpty ((normalizationFibre D x).Cell (n + 1)) :=
  ⟨fun a => hx ((normalization_labels_iff D hD x).mp ⟨leg _ _ a 0⟩)⟩

/-- In every positive degree local exactness holds over the entire ambient scheme. -/
theorem exact_succ (n : ℕ) : (normalizationFibre D x).cochains.ExactAt (n + 1) := by
  by_cases hx : x (IsLocalRing.closedPoint Ω) ∈ D.support
  · exact exact_of_mem D hD x hx _
  have : IsEmpty (labels (normalizationToAmbient D) x) :=
    not_nonempty_iff.mp ((normalization_labels_iff D hD x).not.mpr hx)
  have := (NCStrata.normalization D hD).2.1
  have := unramified_divisorNormalizationToAmbient D
  exact exact_of_empty _ _ n

/-- The cohomology of the stalk off the boundary is the rational
augmentation in degree zero. -/
def augmentation_of_notMem (hD : IsNormalCrossingsDivisor D) (x : Sp Ω ⟶ X)
    (hx : x (IsLocalRing.closedPoint Ω) ∉ D.support) :
    (normalizationFibre D x).cochains.homology 0 ≃ₗ[ℚ] ℚ :=
  have : IsEmpty (labels (normalizationToAmbient D) x) :=
    not_nonempty_iff.mp ((normalization_labels_iff D hD x).not.mpr hx)
  have := (NCStrata.normalization D hD).2.1
  have := unramified_divisorNormalizationToAmbient D
  augmentationOfEmpty _ _

end StackMHS.Boundary.OrderedStalk
