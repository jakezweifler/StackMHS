module

public import StackMHS.Betti.Point.Sub
public import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.NormalizationFiniteness
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleBasics.NormalCrossings.NormalizationEquivalenceForward
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularSmooth

/-!
# Ordered branch spaces of a normal crossings divisor

We use the normalization and the distinct locus of its fibre powers over
the divisor in the pinned Stacks formalization of Tag 0CBR. The distinct
locus is closed since the normalization is unramified, so the branch map
to the ambient scheme remains finite. Regularity from Tag 0CBR implies
smoothness of every positive branch space over a perfect field.

Degree zero of the augmented branch diagram is the ambient scheme.
The zeroth fibre power over the divisor is instead the divisor.
-/

public section

open AlgebraicGeometry CategoryTheory Stacks.Divisors

universe u

namespace StackMHS.NCStrata

/-- Finiteness over the base is preserved by every fibre power. -/
theorem finite_fibrePowerProj {Y T : Scheme.{u}} (f : Y ⟶ T) [IsFinite f] (n : ℕ) :
    IsFinite (fibrePowerProj f n) := by
  induction n with
  | zero => exact inferInstanceAs (IsFinite (𝟙 T))
  | succ n ih =>
    rw [fibrePowerProj_succ]
    infer_instance

section

variable {X : Scheme.{u}} [IsLocallyNoetherian X]
    (D : X.IdealSheafData) (hD : IsNormalCrossingsDivisor D)

include hD

/-- The normalization of a normal crossings divisor is a finite surjective
unramified cover, allowing multiple local branches on a single component. -/
theorem normalization :
    IsFinite (divisorNormalization D) ∧ Unramified (divisorNormalization D) ∧
      Surjective (divisorNormalization D) := by
  have hu := unramified_divisorNormalization_of_isNormalCrossingsDivisor D hD
  exact ⟨isFinite_divisorNormalization D, hu,
    Scheme.surjective_normalization D.subscheme _⟩

/-- The inclusion of distinct tuples is also a closed immersion. -/
theorem distinct_closed (n : ℕ) :
    IsClosedImmersion (normalizationDistinctOpens D n).ι := by
  have := (normalization D hD).2.1
  apply IsClosedImmersion.of_isPreimmersion
  rw [Scheme.Opens.range_ι]
  exact (isClopen_normalizationDistinctLocus D n).1

/-- Ordered distinct branches give a finite unramified map to the ambient scheme. -/
theorem distinct (n : ℕ) :
    IsFinite (normalizationDistinctToAmbient D n) ∧
      Unramified (normalizationDistinctToAmbient D n) := by
  have := (normalization D hD).2.1
  have := finite_fibrePowerProj (divisorNormalization D) n
  have := distinct_closed D hD n
  exact ⟨inferInstance, unramified_normalizationDistinctToAmbient D n⟩

/-- Regularity of every positive branch space, including self-intersections. -/
theorem regular (n : ℕ) (hn : 1 ≤ n) :
    AlgebraicGeometry.IsRegular (normalizationDistinct D n) := by
  obtain ⟨_, h⟩ :=
    (isNormalizationCrossingsDivisor_of_isNormalCrossingsDivisor D hD).2
  exact (h n hn).1

end

/-- Over a perfect field the actual schemes of ordered distinct branches are smooth. -/
theorem smooth {K : Type u} [Field K] [PerfectField K] (X : SchFT K)
    (D : X.X.IdealSheafData) (hD : IsNormalCrossingsDivisor D) (n : ℕ) (hn : 1 ≤ n) :
    Smooth (normalizationDistinctToAmbient D n ≫ X.π) := by
  have := (distinct D hD n).1
  exact smooth_of_isRegular_over_perfectField _ (regular D hD n hn)

end StackMHS.NCStrata
