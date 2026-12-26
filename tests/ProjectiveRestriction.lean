import StackMHS.Weights.ProjectiveRestriction

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (B : SNC K)

-- Even degree zero is covered, including disconnected ambient schemes.
example : (schemeMHS s 0 B.U).W 0 = LinearMap.range (schemePull s 0 B.j).toLinearMap :=
  snc_weight_eq_range s 0 B

example : Function.Surjective (MHSCat.hom (sncGrWeightProjection s i B)).toLinearMap :=
  (MHSCat.epi_iff_surjective _).mp inferInstance

example (B' : SNC K) (u : B ⟶ B') :
    MHSCat.ofHom (schemePull s i u.bar) ≫ sncGrWeightProjection s i B =
      sncGrWeightProjection s i B' ≫
        (MHSCat.grWeight i).map (MHSCat.ofHom (schemePull s i u.U)) :=
  sncGrWeightProjection_natural s i u

#check @Geometry.snc_connected_preimages
#check @Weights.Leray.truncation_qiso
#check @Weights.Leray.lerayWeight_iff_range
#check @snc_leray_iff
#check @snc_weight_eq_range
#check @smooth_mem_weight_iff_from_proper
#check @sncWeightIso
#check @sncGrWeightIso
#check @sncGrWeightProjection_natural
#print axioms Geometry.isConnected_puncturedDisk
#print axioms Geometry.connected_preimages_of_chart
#print axioms Geometry.snc_connected_preimages
#print axioms Weights.Leray.adjoint_bijective
#print axioms Weights.Leray.adjoint_qiso
#print axioms Weights.Leray.pushToR_qisoLE
#print axioms Weights.Leray.truncation_qiso
#print axioms Weights.Leray.lerayWeight_iff_range
#print axioms snc_leray_iff
#print axioms snc_weight_eq_range
#print axioms range_le_weight_of_proper
#print axioms smooth_mem_weight_iff_from_proper
#print axioms MHSCat.coimageWeightIso
#print axioms MHSCat.lowestWeightIso
#print axioms sncWeightIso
#print axioms sncGrWeightIso
#print axioms sncWeightProjection_ι
#print axioms sncWeightProjection_epi
#print axioms sncGrWeightProjection_epi
#print axioms sncGrWeightProjection_ker
#print axioms sncWeightProjection_natural
#print axioms sncGrWeightProjection_natural
