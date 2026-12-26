module

import StackMHS.Boundary.ActionNerve

open CategoryTheory AlgebraicGeometry StackMHS StackMHS.Boundary StackMHS.Betti
open StackMHS.Descent.SimplicialBetti OAI.NumberTheory.Transcendence
open scoped StackMHS.Betti

#check @ClosedFamily.LabelAction.nerveComparison
#check @ClosedFamily.LabelAction.nerveComparison_surjective
#check @ClosedFamily.LabelAction.nerveComparison_ker
#check @ClosedFamily.LabelAction.nerveTopWeightEquiv
#print axioms MHSCat.iso_comap_weight
#print axioms ClosedFamily.LabelAction.nerveComparison
#print axioms ClosedFamily.LabelAction.nerveComparison_surjective
#print axioms ClosedFamily.LabelAction.nerveComparison_ker
#print axioms ClosedFamily.LabelAction.nerveTopWeightEquiv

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
    ∃ f : HB (Sp.pt (RingHom.id ℂ)) ℚ (ActionNerve.nerve a) 2 →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt (RingHom.id ℂ))).chains 1 (by decide),
      Function.Surjective f ∧ LinearMap.ker f =
        (simplicialMHS (RingHom.id ℂ) 2 (ActionNerve.nerve a)).W 3 :=
  ⟨_, b.nerveComparison_surjective (RingHom.id ℂ) A a e sm 2 1 (by decide) p he hp,
    b.nerveComparison_ker (RingHom.id ℂ) A a e sm 2 1 (by decide) p he hp⟩
