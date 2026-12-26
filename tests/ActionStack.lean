module

import StackMHS.Boundary.StackComparison

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open StackMHS.Descent.SimplicialBetti OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti
open StackMHS.SFTStack

universe w

#check @SFTStack.quotient
#check @SFTStack.quotientCohomology
#check @SFTStack.quotientEqualizer
#check @SFTStack.quotient_smooth_projective
#check @FiniteAction.stack
#check @FiniteAction.stackInvariants
#check @FiniteAction.stack_pure

#print axioms SFTStack.fromModel_eq
#print axioms SFTStack.fromModel_natural
#print axioms SFTStack.quotient
#print axioms SFTStack.quotientIso
#print axioms SFTStack.quotientMap
#print axioms SFTStack.quotientCohomology
#print axioms SFTStack.quotientTop
#print axioms SFTStack.quotientProperTop
#print axioms SFTStack.quotientEqualizer
#print axioms SFTStack.quotientEqualizer_ι
#print axioms SFTStack.restrictQuotient_mono
#print axioms SFTStack.quotient_pure
#print axioms SFTStack.quotient_smooth_projective
#print axioms FiniteAction.source_fold
#print axioms FiniteAction.source_finite
#print axioms FiniteAction.source_etale
#print axioms FiniteAction.contains_arrows
#print axioms FiniteAction.stack
#print axioms FiniteAction.stackIso
#print axioms FiniteAction.stackMap
#print axioms FiniteAction.stackInvariants
#print axioms FiniteAction.stack_pure

#check @ClosedFamily.LabelAction.stackComparison
#check @ClosedFamily.LabelAction.stackComparison_surjective
#check @ClosedFamily.LabelAction.stackComparison_ker
#check @ClosedFamily.LabelAction.stackTopWeightEquiv
#print axioms MHSCat.iso_comap_weight
#print axioms ClosedFamily.LabelAction.stackComparison
#print axioms ClosedFamily.LabelAction.stackComparison_surjective
#print axioms ClosedFamily.LabelAction.stackComparison_ker
#print axioms ClosedFamily.LabelAction.stackTopWeightEquiv

/-- For a surface and a one-dimensional boundary complex, H² maps
onto its first homology. Duality of the scheme is the one input. -/
example {G : Type} [Group G] [Finite G] {U : SchFT ℂ} (A : Compactification U)
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ)) (hU : B.Contains U.X)
    (a : G →* End U) {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : D.LabelAction A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (p : MHS.Hom ((schemeMHS (RingHom.id ℂ) 2 U).tensor
      (Compactified.supports (RingHom.id ℂ) A 2).str) (MHS.tate (-2)))
    (he : Compactified.EquivariantPairing (RingHom.id ℂ) A a 2 1 p)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    ∃ f : H (RingHom.id ℂ) 2 (FiniteAction.stack.{w} hS hU a) →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt (RingHom.id ℂ))).chains 1 (by decide),
      Function.Surjective f ∧ LinearMap.ker f =
        (H (RingHom.id ℂ) 2 (FiniteAction.stack.{w} hS hU a)).str.W 3 :=
  ⟨_, b.stackComparison_surjective.{w} (RingHom.id ℂ) A a hS hU e sm 2 1 (by decide) p he hp,
    b.stackComparison_ker.{w} (RingHom.id ℂ) A a hS hU e sm 2 1 (by decide) p he hp⟩
