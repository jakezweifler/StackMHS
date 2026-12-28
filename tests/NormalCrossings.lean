module

import StackMHS.Boundary.NormalCrossings

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Stacks.Divisors
open StackMHS.Boundary StackMHS.Boundary.Ordered

#check NCAtlas.mk
#check NCAtlas.boundary
#check Branches.generator_precompose
#print axioms powerMap_comp
#print axioms select_trans
#print axioms select_zero
#print axioms isPullback_transport
#print axioms select_transport
#print axioms normalizationSquare
#print axioms augmentationEquiv
#print axioms verticesEquiv
#print axioms Branches.generator_precompose
#print axioms Branches.descend_ext
#print axioms NCAtlas.targetSquare
#print axioms NCAtlas.boundary
#print axioms NCAtlas.chartProjection_equalizes
#print axioms NCAtlas.chartProjection_surjective

-- Downstream atlases can forget their stack identification and site data.
example {S : Scheme} (G : GroupoidScheme S) (h : IsLocallyNoetherian G.objects.left)
    (hs : Etale G.source.left) (ht : Etale G.target.left)
    (D : G.objects.left.IdealSheafData) (hr : IsReduced D.subscheme)
    (hn : IsNormalCrossingsDivisor D) (hi : IsInvariantClosedSubscheme G D) :
    (NCAtlas.mk G h hs ht D hr hn hi).branchMap =
      divisorNormalization D ≫ D.subschemeι := rfl

example {S : Scheme} (A : NCAtlas S) (n : ℕ) :
    A.boundary.Cell n =
      Function.Coequalizer (A.sourceMap.app n) (A.targetMap.app n) := rfl
