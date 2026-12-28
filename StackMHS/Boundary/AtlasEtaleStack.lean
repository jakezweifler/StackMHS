module

public import StackMHS.Boundary.AtlasInteriorRelative
public import StackMHS.Boundary.AtlasEtaleBoundary

/-!
# Duality on the quotient of an open substack

For a smooth proper chart and proper étale source, identify ordinary
cohomology of the fppf quotient of the complement with the dual of the
localized relative group. The pairing is normalized on this chart.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory StackMHS.Descent.Groupoid
open scoped TensorProduct

universe w

namespace StackMHS.Boundary.NCAtlas

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] [IsProper A.groupoid.objects.hom]
    [IsProper (source A.groupoid).hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {i m : ℤ} (h : i + m = 2 * (d : ℤ))

local notation "s" => RingHom.id ℂ

def etaleStackPoincare :
    SFTStack.H s i (A.interiorStack.{w} hS) ≃ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  (MHSCat.forget.mapIso (A.interiorCohomology.{w} s i hS)).toLinearEquiv.trans
    (A.etalePoincare s hd h)

def etaleStackPoincareIso :
    SFTStack.H s i (A.interiorStack.{w} hS) ≅
      MHSCat.of ((A.stackRelative m).str.dual.twist (-(d : ℤ))) :=
  A.interiorCohomology.{w} s i hS ≪≫ A.etalePoincareIso s hd h

theorem etaleStackPoincareIso_linear :
    (MHSCat.hom (A.etaleStackPoincareIso.{w} hS hd h).hom).toLinearMap =
      (A.etaleStackPoincare.{w} hS hd h).toLinearMap := rfl

variable (k : ℤ) (hk : -1 ≤ k) (hi : i + k + 1 = 2 * (d : ℤ))

def etaleStackBoundary (hi : i + k + 1 = 2 * (d : ℤ)) :
    SFTStack.H s i (A.interiorStack.{w} hS) →ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  (A.etaleBoundary hd k hk hi).comp (MHSCat.hom (A.interiorCohomology.{w} s i hS).hom).toLinearMap

theorem etaleStackBoundary_surjective :
    Function.Surjective (A.etaleStackBoundary.{w} hS hd k hk hi) :=
  (A.etaleBoundary_surjective hd k hk hi).comp
    (MHSCat.forget.mapIso (A.interiorCohomology.{w} s i hS)).toLinearEquiv.surjective

theorem etaleStackBoundary_eval (x : SFTStack.H s i (A.interiorStack.{w} hS))
    (z : reducedCohomology A.boundary.chains k hk) :
    homologyToDual A.boundary.chains (augmentedDegree k hk)
      (A.etaleStackBoundary.{w} hS hd k hk hi x) z =
      A.etaleStackPoincare.{w} hS hd
        (show i + (k+1) = 2 * (d : ℤ) from (add_assoc i k 1).symm.trans hi)
        x (A.stackInjection k hk z) :=
  A.etaleBoundary_eval hd k hk hi _ z


/-- The chart trace, transported to the ordinary stack functor. -/
def etaleStackTrace (hi : i + k + 1 = 2 * (d : ℤ)) :
    MHS.Hom ((SFTStack.H s i (A.interiorStack.{w} hS)).str.tensor
      (A.stackRelative (k+1)).str) (MHS.tate (-(d : ℤ))) :=
  (A.boundaryTrace hd k hi).comp ((MHSCat.hom (A.interiorCohomology.{w} s i hS).hom).tensor
    (MHS.Hom.id _))

theorem etaleStackTrace_perfect :
    (TensorProduct.curry (A.etaleStackTrace.{w} hS hd k hi).toLinearMap).IsPerfPair := by
  let := A.boundaryTrace_perfect hd k hi
  exact LinearMap.IsPerfPair.compl₁₂ (TensorProduct.curry (A.boundaryTrace hd k hi).toLinearMap)
    (MHSCat.forget.mapIso (A.interiorCohomology.{w} s i hS)).toLinearEquiv (LinearEquiv.refl ℚ _)

omit [IsProper (source A.groupoid).hom] in
theorem etaleStackBoundary_eq :
    A.etaleStackBoundary.{w} hS hd k hk hi =
      A.dualInjection k hk (A.etaleStackTrace.{w} hS hd k hi) :=
  LinearMap.ext fun _ => rfl

theorem etaleStackBoundary_ker :
    LinearMap.ker (A.etaleStackBoundary.{w} hS hd k hk hi) =
      (SFTStack.H s i (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ) - 1) := by
  rw [etaleStackBoundary_eq]
  exact A.dualInjection_ker k hk _ (A.etaleStackTrace_perfect.{w} hS hd k hi)

def etaleStackBoundary_top (hi : i + k + 1 = 2 * (d : ℤ)) :
    Filtered.Graded (SFTStack.H s i (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology A.boundary.chains k hk :=
  A.dualInjection_top k hk _ (A.etaleStackTrace_perfect.{w} hS hd k hi)

theorem etaleStackBoundary_factorization :
    (A.etaleStackBoundary_top.{w} hS hd k hk hi).toLinearMap.comp
      ((SFTStack.H s i (A.interiorStack.{w} hS)).str.projectTopWeight (2 * (d : ℤ))
        (A.dualInjection_weight_top k _ (A.etaleStackTrace_perfect.{w} hS hd k hi))).toLinearMap =
      A.etaleStackBoundary.{w} hS hd k hk hi := by
  rw [etaleStackBoundary_eq]
  exact A.dualInjection_factorization k hk _ (A.etaleStackTrace_perfect.{w} hS hd k hi)

end StackMHS.Boundary.NCAtlas
