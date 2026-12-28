module

public import StackMHS.Boundary.AtlasDuality
public import StackMHS.Duality.GermCone
public import StackMHS.Duality.GermNerve
public import StackMHS.Duality.GermOpen
public import StackMHS.Duality.GermSupported
public import StackMHS.Duality.GermRelativeComparison
public import StackMHS.Geometry.ProperOrbitLocal
public import StackMHS.Geometry.PD.An

/-!
# The geometric cup product for a compactified DM presentation

An invariant germ cochain on the open multiplies one supported away
from the closed divisor. Both comparison maps land in actual Betti
groups. Only joint properness and compact orbit space enter the proof.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Betti.GermSum StackMHS.Descent.Groupoid
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

abbrev germOrdinary := ordinaryOn b A.interiorImmersion
abbrev germSupported := supportedOn b A.pair (openPart b A.interiorImmersion)

theorem germ_openPart :
    openPart b A.interiorImmersion = (Set.range (atLevel b A.pair.hom 0))ᶜ :=
  (A.interior_truePair 0).range_an b

abbrev germProduct : Cx.Pairing A.germOrdinary A.germSupported A.germSupported :=
  Sections.cup (drop b A.ambient 0) (tip b A.ambient) (openPart b A.interiorImmersion)

theorem germProduct_bilinear : A.germProduct.Bilinear ℚ :=
  Sections.cup_bilinear _ _ _

variable [UniversallyClosed (endpoints A.groupoid).hom] [CompactSpace (Orbit A.groupoid b)]

theorem germ_normalized : ∃ c, Normalized b (nerve_faces A.groupoid) c :=
  have := locallyCompactSpace_pt (objects A.groupoid) b
  nerve_normalized A.groupoid b

/-- The ordinary comparison to the rational cohomology of the open subgroupoid. -/
def germOrdinaryEquiv (i : ℤ) : A.germOrdinary.H i ≃ₗ[ℚ] A.ordinary i :=
  openEquiv (f := A.interiorImmersion) A.germ_normalized.choose_spec A.interior_cartesian
    ((A.interior_truePair 0).open_an b) i

/-- The supported comparison to the localized relative group. -/
def germSupportedEquiv (m : ℤ) : A.germSupported.H m ≃ₗ[ℚ] A.stackRelative m :=
  have : ∀ i : ℕ, IsClosedImmersion (A.pair.hom.app (op ⦋i⦌)).hom :=
    fun i => (A.interior_truePair i).closed
  (supportedEquiv b A.pair A.germ_openPart m).trans
    ((Relative.compareStable b A.pair (nerve_faces A.groupoid) A.closed_cartesian
      A.germ_normalized.choose_spec m).trans
      ((pairEquiv (RingHom.id ℂ) A.pair m).trans
        (MHSCat.forget.mapIso (A.relativeIso m)).toLinearEquiv))

variable {i m n : ℤ}

/-- Rational cup product with the second factor supported away from D. -/
def germCup (e : i + m = n) :
    A.ordinary i →ₗ[ℚ] A.stackRelative m →ₗ[ℚ] A.stackRelative n :=
  LinearMap.compr₂
    ((A.germProduct.HLinear A.germProduct_bilinear e).compl₁₂
      (A.germOrdinaryEquiv i).symm.toLinearMap (A.germSupportedEquiv m).symm.toLinearMap)
    (A.germSupportedEquiv n).toLinearMap

theorem germCup_apply (e : i + m = n) (x : A.germOrdinary.H i) (y : A.germSupported.H m) :
    A.germCup e (A.germOrdinaryEquiv i x) (A.germSupportedEquiv m y) =
      A.germSupportedEquiv n (A.germProduct.H e x y) := by
  change A.germSupportedEquiv n (A.germProduct.H e
    ((A.germOrdinaryEquiv i).symm _) ((A.germSupportedEquiv m).symm _)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end StackMHS.Boundary.NCAtlas
