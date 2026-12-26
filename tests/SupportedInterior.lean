import StackMHS.Weights.SupportedInterior

noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

-- Singular models give the quotient description of the pure interior group.
example (U : SchFT K) [Smooth U.π] [IsQuasiProjective U.π] (A : ProperPair U) :
    MHSCat.of (interiorMap s i A).coimage ≅ MHSCat.of (interior s i U) := by
  let : Nonempty (Compactification U) := Compactification.exists_of_quasiProjective U
  exact interiorIso s i A

-- The canonical reduced complement is one instance of the comparison.
example (B : SNC K) [IsDominant B.j.hom] [Nonempty (Compactification B.U)] :
    letI : Smooth (Compactification.ofSNC B).pair.ambient.π := inferInstanceAs (Smooth B.bar.π)
    letI : IsProjective (Compactification.ofSNC B).pair.ambient.π := inferInstanceAs (IsProjective B.bar.π)
    (MHSCat.grWeight i).map (forgetSupport s i B.U) =
      compactSupportTopι s i (Compactification.ofSNC B).pair ≫ sncGrWeightProjection s i B :=
  @snc_grWeight_forgetSupport K _ s i B (Compactification.ofSNC B).boundary
    (Compactification.ofSNC B).inclusion
    (inferInstanceAs (IsClosedImmersion (Compactification.ofSNC B).inclusion.hom))
    (Compactification.ofSNC B).range_inclusion inferInstance

#check @forgetSupport_pair
#check @interiorMap
#check @interiorMap_ker
#check @interiorIso
#check @interiorPull_comp
#check @snc_grWeight_forgetSupport
#print axioms MHSCat.grWeight_map_factor
#print axioms MHSCat.coimageRangeIso
#print axioms MHSCat.coimageRangeIso_ι
#print axioms MHSCat.rangeMap
#print axioms MHSCat.rangeMap_ι
#print axioms forgetSupport_pair
#print axioms interiorMap_ker
#print axioms interiorMap_range
#print axioms interiorIso
#print axioms interiorIso_ι
#print axioms interiorPull
#print axioms interiorPull_ι
#print axioms interiorPull_id
#print axioms interiorPull_comp
#print axioms interiorMap_coimage_pure
#print axioms snc_grWeight_forgetSupport
