module

public import StackMHS.Boundary.AtlasGermStack
public import StackMHS.Boundary.AtlasGermFiltered

/-!
# Mixed Hodge duality and the top weight of a smooth DM pair

Transport the filtered trace to the ordinary stack functor. Its
underlying rational form is the geometric pairing. Dualizing the
weight-zero boundary injection gives the already constructed boundary
map, with kernel precisely the preceding weight step.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Descent.Groupoid
open scoped TensorProduct

universe w

namespace StackMHS.Boundary.NCAtlas

local notation "s" => RingHom.id ℂ

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {i m : ℤ} (e : i + m = 2 * (d : ℤ))

/-- The Tate-valued enhancement of the trace pairing on the quotient. -/
def stackTraceMHS :
    MHS.Hom ((SFTStack.H s i (A.interiorStack.{w} hS)).str.tensor
      (A.stackRelative m).str) (MHS.tate (-(d : ℤ))) :=
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  (A.germTraceMHS hd e).comp ((MHSCat.hom (A.interiorCohomology.{w} s i hS).hom).tensor
    (MHS.Hom.id _))

set_option maxRecDepth 4096 in
theorem stackTraceMHS_apply (x : SFTStack.H s i (A.interiorStack.{w} hS))
    (y : A.stackRelative m) :
    A.stackTraceMHS hS hp hd e (x ⊗ₜ[ℚ] y) = A.stackPairing hS hp hd e x y := by
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  exact A.germTraceMHS_apply hd e (MHSCat.hom (A.interiorCohomology.{w} s i hS).hom x) y

theorem stackTraceMHS_linear :
    TensorProduct.curry (A.stackTraceMHS hS hp hd e).toLinearMap = A.stackPairing hS hp hd e :=
  LinearMap.ext fun x => LinearMap.ext fun y => A.stackTraceMHS_apply hS hp hd e x y

theorem stackTraceMHS_perfect :
    (TensorProduct.curry (A.stackTraceMHS hS hp hd e).toLinearMap).IsPerfPair := by
  rw [stackTraceMHS_linear]
  exact A.stackPairing_perfect hS hp hd e

/-- Poincaré duality on the actual stack with the Tate twist. -/
def stackPoincareIso :
    SFTStack.H s i (A.interiorStack.{w} hS) ≅
      MHSCat.of ((A.stackRelative m).str.dual.twist (-(d : ℤ))) where
  hom := (A.stackTraceMHS hS hp hd e).curryTate
  inv := (A.stackTraceMHS hS hp hd e).curryTateInv (A.stackTraceMHS_perfect hS hp hd e)
  hom_inv_id := MHS.Hom.curryTateInv_comp _ _
  inv_hom_id := MHS.Hom.curryTate_comp _ _

theorem stackPoincareIso_linear :
    (MHSCat.hom (A.stackPoincareIso hS hp hd e).hom).toLinearMap =
      (A.stackPoincare hS hp hd e).toLinearMap :=
  A.stackTraceMHS_linear hS hp hd e

include hd hp in
theorem stack_weight_top (i : ℤ) :
    (SFTStack.H s i (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ)) = ⊤ := by
  have e : i + (2 * (d : ℤ) - i) = 2 * (d : ℤ) := by omega
  exact MHS.topWeight_bound (A.stackTraceMHS hS hp hd e) (A.stackTraceMHS_perfect hS hp hd e)
    (A.stackRelative_nonnegative _)

variable (k : ℤ) (hk : -1 ≤ k) (hi : i + k + 1 = 2 * (d : ℤ))

set_option maxRecDepth 4096 in
theorem stackBoundary_eq :
    A.stackBoundary hS hp hd k hk hi =
      A.dualInjection k hk (A.stackTraceMHS hS hp hd ((add_assoc i k 1).symm.trans hi)) := by
  have := A.compact_chart
  have := A.finite_boundary_chains (augmentedDegree k hk)
  apply LinearMap.ext
  intro x
  apply (homologyDualEquiv A.boundary.chains (augmentedDegree k hk)).injective
  apply LinearMap.ext
  intro z
  have e : i + (k + 1) = 2 * (d : ℤ) := (add_assoc i k 1).symm.trans hi
  exact (A.stackBoundary_eval hS hp hd k hk hi x z).trans
    (((A.dualInjection_eval k hk (A.stackTraceMHS hS hp hd e) x z).trans
      (A.stackTraceMHS_apply hS hp hd e x (A.stackInjection k hk z))).symm)

theorem stackBoundary_ker :
    LinearMap.ker (A.stackBoundary hS hp hd k hk hi) =
      (SFTStack.H s i (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ) - 1) := by
  rw [stackBoundary_eq]
  exact A.dualInjection_ker k hk _
    (A.stackTraceMHS_perfect hS hp hd ((add_assoc i k 1).symm.trans hi))

/-- Top weight in ordinary cohomology, with the ambient components as augmentation. -/
def stackBoundary_top :
    Filtered.Graded (SFTStack.H s i (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology A.boundary.chains k hk :=
  A.dualInjection_top k hk _
    (A.stackTraceMHS_perfect hS hp hd ((add_assoc i k 1).symm.trans hi))

theorem stackBoundary_factorization :
    (A.stackBoundary_top hS hp hd k hk hi).toLinearMap.comp
      ((SFTStack.H s i (A.interiorStack.{w} hS)).str.projectTopWeight (2 * (d : ℤ))
        (A.stack_weight_top hS hp hd i)).toLinearMap = A.stackBoundary hS hp hd k hk hi := by
  rw [stackBoundary_eq]
  exact A.dualInjection_factorization k hk _
    (A.stackTraceMHS_perfect hS hp hd ((add_assoc i k 1).symm.trans hi))

end StackMHS.Boundary.NCAtlas
