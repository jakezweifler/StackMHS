module

public import StackMHS.Boundary.GeometricRow
public import StackMHS.Boundary.OrderedBaseChange
public import StackMHS.Geometry.NCStrataPower

/-!
# Ordered normal crossings strata in the category of separated finite-type schemes

The empty tuple maps to the ambient scheme, and arity one to the normalization.
For any embedding of the field into ℂ, applying `SFTBranches.geometricRow`
gives the sign subspaces and the alternating differentials in mixed Hodge structures.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Divisors

namespace StackMHS.Boundary.Ordered

variable {S : Scheme.{0}} (X : SFT S) {B : Scheme.{0}}
    (ν : B ⟶ X.X) [IsFinite ν] [Unramified ν]

/-- The actual ordered distinct spaces, including arity zero. -/
def diagram : SFTBranches S where
  level n :=
    have : IsFinite (point ν n) := NCStrata.finiteDistinct ν n
    have : IsSFT (point ν n) := {}
    ⟨(distinctOpen ν n).toScheme, point ν n ≫ X.π⟩
  pull ι := ⟨select ν ι, select_point_assoc ν ι X.π⟩
  pull_refl n := SFT.Hom.ext (select_refl ν n)
  pull_trans f g := SFT.Hom.ext (select_trans ν f g)

/-- The ordered diagram remains proper over the base when the ambient is proper. -/
theorem proper_diagram [IsProper X.π] (n : ℕ) :
    IsProper ((diagram X ν).level n).π := by
  have : IsFinite (point ν n) := NCStrata.finiteDistinct ν n
  change IsProper (point ν n ≫ X.π)
  infer_instance

section

variable {K : Type} [Field K] (Y : SchFT K) (D : Y.X.IdealSheafData)
    (hD : IsNormalCrossingsDivisor D)

/-- The augmented normal crossings diagram of a scheme. -/
def divisorDiagram (hD : IsNormalCrossingsDivisor D) : SFTBranches (Sp K) :=
  have := (NCStrata.normalization D hD).2.1
  have := unramified_divisorNormalizationToAmbient D
  have := isFinite_divisorNormalizationToAmbient D
  diagram Y (normalizationToAmbient D)

theorem proper_divisorDiagram [IsProper Y.π] (n : ℕ) :
    IsProper ((divisorDiagram Y D hD).level n).π := by
  have := (NCStrata.normalization D hD).2.1
  have := unramified_divisorNormalizationToAmbient D
  have := isFinite_divisorNormalizationToAmbient D
  exact proper_diagram Y (normalizationToAmbient D) n

theorem smooth_divisorDiagram [PerfectField K] [Smooth Y.π] (n : ℕ) :
    Smooth ((divisorDiagram Y D hD).level n).π := by
  change Smooth (((distinctOpen (normalizationToAmbient D) n).ι ≫ _) ≫ Y.π)
  rw [Category.assoc]
  exact NCStrata.smoothAmbientDistinct Y D hD n

end
end StackMHS.Boundary.Ordered
