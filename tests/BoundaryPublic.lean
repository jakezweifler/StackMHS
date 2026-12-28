module

import StackMHS.Stacks

/-!
Use the public stack entry point with the hypotheses of the fixed-pair
theorem. The two scheme structure maps are separated of finite type.
Properness is imposed on the ambient quotient alone.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS StackMHS.Boundary

universe w

noncomputable section

variable (A : NCAtlas (Sp ℂ))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom]
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    (k : ℤ) (hk : -1 ≤ k)

-- Specialize to the ordinary cohomological degree 2d − k − 1.
example :
    Function.Surjective
      (A.stackBoundary hS hp hd (i := 2 * (d : ℤ) - k - 1) k hk (by omega)) :=
  A.stackBoundary_surjective hS hp hd (i := 2 * (d : ℤ) - k - 1) k hk (by omega)

example :
    Filtered.Graded
      (SFTStack.H (RingHom.id ℂ) (2 * (d : ℤ) - k - 1) (A.interiorStack.{w} hS)).str.W
      (2 * (d : ℤ)) ≃ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  A.stackBoundary_top hS hp hd (i := 2 * (d : ℤ) - k - 1) k hk (by omega)

example :
    (MHSCat.grWeight (2 * (d : ℤ))).obj
      (SFTStack.H (RingHom.id ℂ) (2 * (d : ℤ) - k - 1) (A.interiorStack.{w} hS)) ≅
      A.boundaryHomologyMHS d k hk :=
  A.stackBoundary_topIso hS hp hd (i := 2 * (d : ℤ) - k - 1) k hk (by omega)

-- Every rational boundary class has an ordinary preimage under the Hodge quotient.
example (z : reducedHomology A.boundary.chains k hk) :
    ∃ x : SFTStack.H (RingHom.id ℂ) (2 * (d : ℤ) - k - 1) (A.interiorStack.{w} hS),
      MHSCat.hom (A.stackBoundaryMHS hS hp hd (i := 2 * (d : ℤ) - k - 1) k hk (by omega)) x = z := by
  have hi : 2 * (d : ℤ) - k - 1 + k + 1 = 2 * (d : ℤ) := by omega
  obtain ⟨x,hx⟩ := A.stackBoundary_surjective hS hp hd k hk hi z
  exact ⟨x, (DFunLike.congr_fun (A.stackBoundaryMHS_linear hS hp hd k hk hi) x).trans hx⟩

#check @NCAtlas.stackBoundary
#check @NCAtlas.stackBoundary_surjective
#check @NCAtlas.stackBoundary_top
#check @NCAtlas.stackBoundary_topIso
#print axioms NCAtlas.stackPairing
#print axioms NCAtlas.stackTraceMHS
#print axioms NCAtlas.stackBoundary
#print axioms NCAtlas.stackBoundary_surjective
#print axioms NCAtlas.stackBoundary_top
#print axioms NCAtlas.stackBoundary_topIso
#print axioms NCAtlas.stackBoundarySequence
