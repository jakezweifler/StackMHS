module

import StackMHS.Boundary.AtlasGermTate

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

-- The mixed Hodge boundary comparison does not need properness.
example (k : ℤ) (hk : -1 ≤ k) :
    A.boundaryCohomologyMHS k hk ≅ (MHSCat.weight 0).obj (A.stackRelative (k+1)) :=
  A.stackWeightZeroIso k hk

example (k : ℤ) (hk : -1 ≤ k) :
    (MHSCat.grWeight (2 * (d : ℤ))).obj (SFTStack.H s (2*d-k-1) (A.interiorStack.{w} hS)) ≅
      A.boundaryHomologyMHS d k hk :=
  A.stackBoundary_topIso hS hp hd k hk (by omega)

example (k : ℤ) (hk : -1 ≤ k) :
    (A.stackBoundarySequence hS hp hd (i := 2*d-k-1) k hk (by omega)).ShortExact :=
  A.stackBoundary_shortExact hS hp hd k hk _

#check @NCAtlas.stackRelative_hodge_zero
#check @NCAtlas.stackWeightZeroIso
#check @NCAtlas.stackBoundary_topIso
#check @NCAtlas.stackBoundaryMHS
#check @NCAtlas.stackBoundary_shortExact
#print axioms Betti.SimplicialPair.hodge_zero
#print axioms MHS.toWeightZero
#print axioms MHS.fromDualZero
#print axioms NCAtlas.stackRelative_hodge_zero
#print axioms NCAtlas.stackWeightZeroIso
#print axioms NCAtlas.stackWeightZeroIso_linear
#print axioms NCAtlas.stackInjectionMHS_linear
#print axioms NCAtlas.dualInjection_topIso
#print axioms NCAtlas.dualInjection_topIso_linear
#print axioms NCAtlas.stackBoundary_topIso
#print axioms NCAtlas.stackBoundary_topIso_linear
#print axioms NCAtlas.stackBoundaryMHS
#print axioms NCAtlas.stackBoundaryMHS_linear
#print axioms NCAtlas.stackBoundaryMHS_ker
#print axioms NCAtlas.stackBoundary_shortExact
