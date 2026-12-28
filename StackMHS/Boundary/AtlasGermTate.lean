module

public import StackMHS.Boundary.AtlasGermTop
public import StackMHS.Boundary.AtlasTate

/-!
# The boundary quotient as a Tate structure

For a smooth proper DM pair the top graded isomorphism is a Hodge
isomorphism when reduced boundary homology is given type (d,d).
The quotient map in the resulting short exact sequence is the map
defined by evaluation against the geometric boundary injection.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

universe w

namespace StackMHS.Boundary.NCAtlas

local notation "s" => RingHom.id ℂ

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {i : ℤ} (k : ℤ) (hk : -1 ≤ k) (hi : i + k + 1 = 2 * (d : ℤ))

/-- Top weight of the open stack as reduced boundary homology twisted by −d. -/
def stackBoundary_topIso :
    (MHSCat.grWeight (2 * (d : ℤ))).obj (SFTStack.H s i (A.interiorStack.{w} hS)) ≅
      A.boundaryHomologyMHS d k hk :=
  A.dualInjection_topIso k hk _
    (A.stackTraceMHS_perfect hS hp hd ((add_assoc i k 1).symm.trans hi))

theorem stackBoundary_topIso_linear :
    (MHSCat.hom (A.stackBoundary_topIso hS hp hd k hk hi).hom).toLinearMap =
      (A.stackBoundary_top hS hp hd k hk hi).toLinearMap := rfl

/-- The geometric boundary map as a morphism of mixed Hodge structures. -/
def stackBoundaryMHS :
    SFTStack.H s i (A.interiorStack.{w} hS) ⟶ A.boundaryHomologyMHS d k hk :=
  (MHSCat.hom (A.stackBoundary_topIso hS hp hd k hk hi).hom).comp
    ((SFTStack.H s i (A.interiorStack.{w} hS)).str.projectTopWeight (2 * (d : ℤ))
      (A.stack_weight_top hS hp hd i))

theorem stackBoundaryMHS_linear :
    (MHSCat.hom (A.stackBoundaryMHS hS hp hd k hk hi)).toLinearMap =
      A.stackBoundary hS hp hd k hk hi :=
  A.stackBoundary_factorization hS hp hd k hk hi

theorem stackBoundaryMHS_ker :
    (MHSCat.hom (A.stackBoundaryMHS hS hp hd k hk hi)).toLinearMap.ker =
      (SFTStack.H s i (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ) - 1) := by
  rw [stackBoundaryMHS_linear]
  exact A.stackBoundary_ker hS hp hd k hk hi

/-- The preceding weight step, the ordinary group, and the boundary. -/
def stackBoundarySequence : ShortComplex MHSCat.{0} :=
  ShortComplex.mk
    ((MHSCat.weightι (2 * (d : ℤ) - 1)).app (SFTStack.H s i (A.interiorStack.{w} hS)))
    (A.stackBoundaryMHS hS hp hd k hk hi) (by
      apply MHSCat.hom_ext
      apply LinearMap.ext
      intro x
      have h : x.val ∈ (MHSCat.hom (A.stackBoundaryMHS hS hp hd k hk hi)).toLinearMap.ker :=
        (A.stackBoundaryMHS_ker hS hp hd k hk hi).symm ▸ x.property
      exact LinearMap.mem_ker.mp h)

theorem stackBoundary_shortExact :
    (A.stackBoundarySequence hS hp hd k hk hi).ShortExact := by
  apply (MHSCat.shortExact_iff _).mpr
  let W := (SFTStack.H s i (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ) - 1)
  refine ⟨W.subtype_injective, ?_, ?_⟩
  · change Function.Exact W.subtype
      (MHSCat.hom (A.stackBoundaryMHS hS hp hd k hk hi)).toLinearMap
    rw [LinearMap.exact_iff, Submodule.range_subtype, stackBoundaryMHS_ker]
  · change Function.Surjective (MHSCat.hom (A.stackBoundaryMHS hS hp hd k hk hi)).toLinearMap
    rw [stackBoundaryMHS_linear]
    exact A.stackBoundary_surjective hS hp hd k hk hi

end StackMHS.Boundary.NCAtlas
