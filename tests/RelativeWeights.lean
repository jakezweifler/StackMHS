module

import StackMHS.Boundary.RelativeWeights

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti StackMHS.Descent.SimplicialBetti StackMHS.Boundary
open Compactified

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
    {U : SchFT K} (A : Compactification U) (a : G →* End U)
    {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : ClosedFamily.LabelAction D A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

/-- The surface degree of the comparison needs only a perfect pairing
of the two actual simplicial groups. -/
theorem relative_surface
    (q : MHS.Hom ((simplicialMHS s 2 (ActionNerve.nerve a)).tensor
      (nerveSupports s A a 2).str) (MHS.tate (-2)))
    (hq : (TensorProduct.curry q.toLinearMap).IsPerfPair) :
    Function.Surjective (b.relativeComparison s A a e sm 2 1 (by decide) q) :=
  b.relativeComparison_surjective s A a e sm 2 1 (by decide) q hq

/-- The augmentation degree compares with actual degree-zero compact supports. -/
noncomputable def relative_empty_degree :
    reducedCohomology (b.orbitComplex (Sp.pt s)).chains (-1) (by decide) ≃ₗ[ℚ]
      (nerveSupports s A a 0).str.W 0 :=
  b.nerveWeightZeroEquiv s A a e sm (-1) (by decide)

open ClosedFamily.LabelAction

#print axioms nerve_nonnegative
#print axioms nervePairing
#print axioms nervePairing_perfect
#print axioms nerveWeightZeroEquiv
#print axioms nerveWeightZeroEquiv_apply
#print axioms relativeComparison
#print axioms relativeComparison_surjective
#print axioms relativeComparison_ker
#print axioms relativeTopWeightEquiv
#print axioms nerveComparison_eq
#print axioms relative_surface
#print axioms relative_empty_degree
