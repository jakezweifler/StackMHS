module

public import StackMHS.Hodge.PresentationPairBounds
public import StackMHS.Boundary.AtlasInterior
public import StackMHS.Boundary.PresentationWeightZero
public import StackMHS.Boundary.OrderedFullFinite

/-!
# Dualizing the geometric boundary injection

The trace is supplied by the relevant geometric duality theorem. Evaluation
against a cohomology class of the boundary is exactly pairing with its
canonical image in the relative group.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace StackMHS.Boundary.NCAtlas

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

/-- Ordinary cohomology of the groupoid on the open complement. -/
abbrev ordinary (i : ℤ) :=
  GroupoidBetti.cohomology (RingHom.id ℂ) i A.interior.groupoid

omit [IsSFT A.groupoid.arrows.hom] in
theorem compact_chart : CompactSpace A.groupoid.objects.left :=
  QuasiCompact.compactSpace_of_compactSpace A.groupoid.objects.hom

variable [Smooth A.groupoid.objects.hom] (k : ℤ) (hk : -1 ≤ k)
    {H : MHSCat.{0}} {d : ℕ}
    (p : MHS.Hom (H.str.tensor (A.stackRelative (k+1)).str) (MHS.tate (-(d : ℤ))))

/-- Transpose of the actual weight-zero injection via a trace pairing. -/
def dualInjection : H →ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  mapOfPairing A.boundary.chains (augmentedDegree k hk)
    (TensorProduct.curry p.toLinearMap) (A.stackInjection k hk)

theorem dualInjection_eval (x : H) (z : reducedCohomology A.boundary.chains k hk) :
    homologyToDual A.boundary.chains (augmentedDegree k hk) (A.dualInjection k hk p x) z =
      p (x ⊗ₜ[ℚ] A.stackInjection k hk z) := by
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  exact mapOfPairing_eval _ _ (TensorProduct.curry p.toLinearMap) (A.stackInjection k hk) x z

variable (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)
include hp

theorem dualInjection_surjective : Function.Surjective (A.dualInjection k hk p) := by
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  exact mapOfPairing_surjective _ _ _ _ hp (A.stackInjection_injective k hk)

theorem dualInjection_ker :
    LinearMap.ker (A.dualInjection k hk p) = H.str.W (2 * (d : ℤ) - 1) := by
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  let e := weightZeroDualEquiv A.boundary.chains A.stackRelative k hk (A.stackWeightZeroEquiv k hk)
  have he : A.dualInjection k hk p = e.toLinearMap.comp (p.pairWeight 0).toLinearMap :=
    LinearMap.ext fun _ => rfl
  rw [he, LinearMap.ker_comp_of_ker_eq_bot _ e.ker]
  exact p.pairWeight_ker hp (show 2 * (d : ℤ) + 0 = -2 * -(d : ℤ) by omega)

omit hp [Smooth A.groupoid.objects.hom] in
theorem stackRelative_nonnegative (i : ℤ) : (A.stackRelative i).str.W (-1) = ⊥ :=
  (Presentation.Pair.localized_weights (RingHom.id ℂ) i A.localizedPair).1

omit [Smooth A.groupoid.objects.hom] in
theorem dualInjection_weight_top : H.str.W (2 * (d : ℤ)) = ⊤ :=
  MHS.topWeight_bound p hp (A.stackRelative_nonnegative _)

/-- The top graded piece, dual to weight zero on the relative group. -/
def dualInjection_top :
    Filtered.Graded H.str.W (2 * (d : ℤ)) ≃ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  (MHS.topWeightEquiv p hp (A.stackRelative_nonnegative _)).trans
    (weightZeroDualEquiv A.boundary.chains A.stackRelative k hk (A.stackWeightZeroEquiv k hk))

theorem dualInjection_factorization :
    (A.dualInjection_top k hk p hp).toLinearMap.comp
      (H.str.projectTopWeight (2 * (d : ℤ)) (A.dualInjection_weight_top k p hp)).toLinearMap =
      A.dualInjection k hk p :=
  LinearMap.ext fun _ => rfl

end StackMHS.Boundary.NCAtlas
