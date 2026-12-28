import StackMHS.Hodge.EtaleGroupoid
open CategoryTheory AlgebraicGeometry Stacks.Groupoids
open StackMHS StackMHS.Descent.Groupoid StackMHS.GroupoidBetti

#check @nerveMap_denseOpen
#check @invariantNerve_components
#check @weightZeroIso_of_dense
#check @weightZero_vanishes
#print axioms isPullback_nerveMap_tail
#print axioms invariantSource_square
#print axioms invariantNerve_denseOpen
#print axioms StackMHS.Weights.SimplicialTower.isIso_componentPull_of_bijective_components
#print axioms MHSCat.weight_bot_of_weightMono
#print axioms invariantNerve_components
#print axioms weightZeroIso_of_dense
#print axioms weightZero_finiteEtale
#print axioms weightZero_vanishes

example (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Smooth (objects G).π] [Etale (source G).hom]
    [IsQuasiProjective (objects G).π] [IsQuasiProjective (arrows G).π] :
    (structureOnNerve (RingHom.id ℂ) 1 G).W 0 = ⊥ := by
  simpa using weightZero_vanishes (RingHom.id ℂ) G 1 (by decide)
