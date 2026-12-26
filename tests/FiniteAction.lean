module

import StackMHS.Boundary.PresentationComparison

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open StackMHS.Descent.SimplicialBetti OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti StackMHS.FiniteAction

#check @FiniteAction.nerveIso
#check @FiniteAction.invariantsIso
#check @FiniteAction.viaPresentation
#print axioms FiniteAction.groupoid
#print axioms FiniteAction.arrowsIso
#print axioms FiniteAction.edge_comp
#print axioms FiniteAction.simplex_normalize
#print axioms FiniteAction.simplexColimit
#print axioms FiniteAction.natural
#print axioms FiniteAction.nerveIso
#print axioms FiniteAction.invariantsIso
#print axioms FiniteAction.invariantsIso_apply
#print axioms FiniteAction.viaPresentation_trans
#print axioms FiniteAction.localizedIso_trans

#check @ClosedFamily.LabelAction.presentationComparison
#check @ClosedFamily.LabelAction.presentationComparison_surjective
#check @ClosedFamily.LabelAction.presentationComparison_ker
#check @ClosedFamily.LabelAction.presentationTopWeightEquiv
#print axioms ClosedFamily.LabelAction.presentationComparison
#print axioms ClosedFamily.LabelAction.presentationComparison_surjective
#print axioms ClosedFamily.LabelAction.presentationComparison_ker
#print axioms ClosedFamily.LabelAction.presentationTopWeightEquiv

/-- For a surface and a one-dimensional boundary complex, H² maps
onto its first homology. Duality of the scheme is the one input. -/
example {G : Type} [Group G] [Finite G] {U : SchFT ℂ} (A : Compactification U)
    (a : G →* End U) {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : D.LabelAction A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (p : MHS.Hom ((schemeMHS (RingHom.id ℂ) 2 U).tensor
      (Compactified.supports (RingHom.id ℂ) A 2).str) (MHS.tate (-2)))
    (he : Compactified.EquivariantPairing (RingHom.id ℂ) A a 2 1 p)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    ∃ f : GroupoidBetti.cohomology (RingHom.id ℂ) 2 (FiniteAction.groupoid a) →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt (RingHom.id ℂ))).chains 1 (by decide),
      Function.Surjective f ∧ LinearMap.ker f =
        (GroupoidBetti.cohomology (RingHom.id ℂ) 2 (FiniteAction.groupoid a)).str.W 3 :=
  ⟨_, b.presentationComparison_surjective (RingHom.id ℂ) A a (Iso.refl _) e sm 2 1 (by decide) p he hp,
    b.presentationComparison_ker (RingHom.id ℂ) A a (Iso.refl _) e sm 2 1 (by decide) p he hp⟩
