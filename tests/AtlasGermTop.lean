module

import StackMHS.Boundary.AtlasGermTop

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS StackMHS.Boundary

universe w

noncomputable section

local notation "s" => RingHom.id ℂ

-- Only the ambient stack is assumed proper.
variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)

example (m : ℤ) :
    SFTStack.H s (2*d-m) (A.interiorStack.{w} hS) ≅
      MHSCat.of ((A.stackRelative m).str.dual.twist (-(d : ℤ))) :=
  A.stackPoincareIso hS hp hd (sub_add_cancel (2*(d : ℤ)) m)

example (k : ℤ) (hk : -1 ≤ k) :
    Filtered.Graded (SFTStack.H s (2*d-k-1) (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ))
      ≃ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  A.stackBoundary_top hS hp hd k hk (by omega)

-- Degree −1 includes the case of the empty boundary.
example :
    Filtered.Graded (SFTStack.H s (2*d) (A.interiorStack.{w} hS)).str.W (2 * (d : ℤ))
      ≃ₗ[ℚ] reducedHomology A.boundary.chains (-1) le_rfl :=
  A.stackBoundary_top hS hp hd (-1) le_rfl (by omega)

#check @NCAtlas.germPairing_filtered
#check @NCAtlas.stackTraceMHS
#check @NCAtlas.stackPoincareIso
#check @NCAtlas.stack_weight_top
#check @NCAtlas.stackBoundary_ker
#check @NCAtlas.stackBoundary_top
#check @NCAtlas.stackBoundary_factorization
#print axioms NCAtlas.germPairing_filtered
#print axioms NCAtlas.germTraceMHS_apply
#print axioms NCAtlas.germTraceMHS_linear
#print axioms NCAtlas.germTraceMHS_perfect
#print axioms NCAtlas.germPoincareIso
#print axioms NCAtlas.germPoincareIso_linear
#print axioms NCAtlas.stackTraceMHS_apply
#print axioms NCAtlas.stackTraceMHS_linear
#print axioms NCAtlas.stackTraceMHS_perfect
#print axioms NCAtlas.stackPoincareIso
#print axioms NCAtlas.stackPoincareIso_linear
#print axioms NCAtlas.stack_weight_top
#print axioms NCAtlas.stackBoundary_eq
#print axioms NCAtlas.stackBoundary_ker
#print axioms NCAtlas.stackBoundary_top
#print axioms NCAtlas.stackBoundary_factorization
