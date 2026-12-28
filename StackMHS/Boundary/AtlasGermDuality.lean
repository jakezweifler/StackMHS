module

public import StackMHS.Boundary.AtlasGermTransport
public import StackMHS.Duality.GermIntegral

/-!
# Rational Poincaré duality with nonproper étale charts

Integration on the compactified pair is determined by the oriented
local traces divided by the orders of the chart groups. Cup with
ordinary classes on the open and then integrate. Both input spaces
are the original cohomology groups of the presentation.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Function
open StackMHS.Descent.Groupoid StackMHS.Betti.GermSum

namespace StackMHS.Boundary.NCAtlas

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper (endpoints A.groupoid).hom]
    [CompactSpace (Orbit A.groupoid b)] {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {i m : ℤ} (e : i + m = 2 * (d : ℤ))

/-- Orbifold integration of relative classes on the given compactification. -/
def germIntegral : Module.Dual ℚ (A.stackRelative (2*d)) :=
  (Slice.integral hd A.isOpen_germOpen A.saturated_germOpen).comp
    (A.objSupportedEquiv (2*d)).symm.toLinearMap

def germPairing (e : i + m = 2 * (d : ℤ)) :
    A.ordinary i →ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  (A.germCup e).compr₂ (A.germIntegral hd)

theorem germPairing_apply (x : A.ordinary i) (y : A.stackRelative m) :
    A.germPairing hd e x y = A.germIntegral hd (A.germCup e x y) := rfl

theorem germPairing_bijective : Bijective (A.germPairing hd e) := by
  have hp := Slice.integral_bijective hd A.isOpen_germOpen A.saturated_germOpen e
  refine Slice.bijective_transport (A.objOrdinaryEquiv i).symm (A.objSupportedEquiv m).symm
    _ _ 1 one_ne_zero ?_ hp
  intro x y
  obtain ⟨u,rfl⟩ := (A.objOrdinaryEquiv i).surjective x
  obtain ⟨v,rfl⟩ := (A.objSupportedEquiv m).surjective y
  rw [germPairing_apply, objEquiv_cup, one_mul, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]
  exact congrArg (Slice.integral hd A.isOpen_germOpen A.saturated_germOpen)
    ((A.objSupportedEquiv (2*d)).symm_apply_apply _)

theorem germPairing_perfect : (A.germPairing hd e).IsPerfPair :=
  LinearMap.IsPerfPair.of_bijective _ (A.germPairing_bijective hd e)

def germPoincare : A.ordinary i ≃ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  LinearEquiv.ofBijective (A.germPairing hd e) (A.germPairing_bijective hd e)

variable (k : ℤ) (hk : -1 ≤ k) (hi : i + k + 1 = 2 * (d : ℤ))

/-- Evaluate on the geometric weight-zero boundary classes. -/
def germBoundary (hi : i + k + 1 = 2 * (d : ℤ)) :
    A.ordinary i →ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  mapOfPairing A.boundary.chains (augmentedDegree k hk)
    (A.germPairing hd ((add_assoc i k 1).symm.trans hi)) (A.stackInjection k hk)

set_option maxRecDepth 4096 in
theorem germBoundary_eval (x : A.ordinary i) (z : reducedCohomology A.boundary.chains k hk) :
    homologyToDual A.boundary.chains (augmentedDegree k hk) (A.germBoundary hd k hk hi x) z =
      A.germPairing hd ((add_assoc i k 1).symm.trans hi) x (A.stackInjection k hk z) := by
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  exact mapOfPairing_eval A.boundary.chains (augmentedDegree k hk)
    (A.germPairing hd ((add_assoc i k 1).symm.trans hi)) (A.stackInjection k hk) x z

theorem germBoundary_surjective : Surjective (A.germBoundary hd k hk hi) := by
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  exact mapOfPairing_surjective _ _ _ _ (A.germPairing_perfect hd ((add_assoc i k 1).symm.trans hi))
    (A.stackInjection_injective k hk)

end StackMHS.Boundary.NCAtlas
