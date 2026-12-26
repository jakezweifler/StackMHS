module

import StackMHS.Hodge.CompactSupportProper

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence StackMHS
open StackMHS.Betti

namespace StackMHS.Compactification

#check @common
#check @Hom.properExcision
#check @exists_of_smooth
#check @relativeProperIso
#check @compactSupport
#check @compactSupportIso_natural
#check @properSupportIso

#print axioms Geometry.dominant_toImage
#print axioms Geometry.ext_of_dense
#print axioms common
#print axioms first
#print axioms second
#print axioms Hom.cartesian_open
#print axioms Hom.preimage_boundary
#print axioms Hom.boundaryMap
#print axioms Hom.properExcision
#print axioms exists_of_smooth
#print axioms pairFunctor
#print axioms relativeFunctor
#print axioms relative_weight_exact
#print axioms relativeDelta_natural
#print axioms relativeExcisionIso
#print axioms relativeProperIso
#print axioms pullIso
#print axioms compare_pullIso
#print axioms compare_trans
#print axioms compare_symm
#print axioms compactSupportIso_natural
#print axioms empty_projection_bijective
#print axioms properSupportIso
#print axioms properModelIso_natural

noncomputable section

set_option linter.concreteInstances false
variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    (U : SchFT K)

/-- Two proper models of a smooth quasi-projective scheme give the
same object up to canonical isomorphism, even along a third model. -/
example [CharZero K] [Smooth U.π] [IsQuasiProjective U.π] :
    ∃ A : Compactification U, ∀ B C : Compactification U,
      compare s i A B ≪≫ compare s i B C = compare s i A C := by
  obtain ⟨A⟩ := exists_of_smooth U
  exact ⟨A, fun B C => compare_trans s i A B C⟩

/-- Degree two with compact supports on a smooth projective scheme
agrees with a pure object. -/
example [Smooth U.π] [IsProjective U.π] (A : Compactification U) :
    ∃ M : MHSCat.{0}, Nonempty (A.supported s 2 ≅ M) ∧ M.str.IsPure 2 :=
  let : IsProper U.π := IsProjective.isProper _
  ⟨_, ⟨properModelIso s 2 U A⟩, singularMHS_pure s 2 U⟩

end
end StackMHS.Compactification
