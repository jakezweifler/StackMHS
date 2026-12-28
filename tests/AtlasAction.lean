import StackMHS.Boundary.AtlasAction

open AlgebraicGeometry CategoryTheory Stacks.Divisors
open StackMHS StackMHS.Compactification.Action

#check ncAtlas
#check ncPairIso
#check ncLocalizedPairIso
#check ncLocalizedInteriorIso
#print axioms FiniteAction.mapArrows_pullback
#print axioms FiniteAction.mapArrows_target_pullback
#print axioms FiniteAction.invariant_ker
#print axioms Descent.Groupoid.fullyFaithfulOfSource
#print axioms Presentation.exists_iso_of_embeddings
#print axioms ncInvariant
#print axioms ncAtlas
#print axioms ncPairIso
#print axioms ncLocalizedPairIso
#print axioms ncOpenRange
#print axioms ncInteriorIso
#print axioms ncInteriorIso_hom
#print axioms ncLocalizedInteriorIso

noncomputable section

variable {K : Type} [Field K] {G : Type} [Group G] [Finite G]
    {U : SchFT K} {X : Compactification U} {a : G →* End U}
    (r : X.Action a) (hD : IsNormalCrossingsDivisor X.ideal)

example : (Presentation.Pair.project _).obj r.presentationPair ≅
    (Presentation.Pair.project _).obj (r.ncAtlas hD).presentationPair :=
  r.ncLocalizedPairIso hD

example : (Presentation.project _).obj (FiniteAction.presentation a) ≅
    (Presentation.project _).obj (r.ncAtlas hD).interior :=
  r.ncLocalizedInteriorIso hD

example [Smooth X.ambient.π] : Smooth (r.ncAtlas hD).groupoid.objects.hom :=
  inferInstance
