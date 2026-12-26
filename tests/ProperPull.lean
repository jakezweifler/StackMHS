module

import StackMHS.Hodge.ForgetSupport
import StackMHS.Geometry.ProjectiveModel

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence StackMHS
open StackMHS.Betti StackMHS.Compactification
open scoped StackMHS.Compactification.Extension

#check @exists_projective
#check @Extension.cartesian_open
#check @properPull_eq
#check @properPull_comp
#check @forgetSupport_natural
#check @forgetSupport_proper

#print axioms graphClosure
#print axioms graphFirst
#print axioms graphSecond
#print axioms Extension.cartesian_open
#print axioms Extension.preimage_boundary
#print axioms Extension.boundaryMap
#print axioms Extension.pullBy_unique
#print axioms properPull_model
#print axioms properPull_id
#print axioms properPull_comp
#print axioms singularFunctor
#print axioms forgetSupport_model
#print axioms forgetSupport_natural
#print axioms forgetSupport_proper
#print axioms quasiProjective_iff
#print axioms exists_projective

set_option linter.concreteInstances false
variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {U V : SchFT K}

/-- A projective model is available without smoothness assumptions. -/
example [IsQuasiProjective U.π] (A : Compactification U) :
    ∃ B : Compactification U, IsProjective B.ambient.π ∧
      Nonempty (A.supported s i ≅ B.supported s i) := by
  obtain ⟨B, h⟩ := exists_projective U
  exact ⟨B, h, ⟨Compactification.compare s i A B⟩⟩

/-- On proper schemes the proper pullback computes ordinary pullback. -/
example [IsProper U.π] [IsProper V.π] (g : U ⟶ V) [IsProper g.hom] :
    @properPull K _ _ s i U V ⟨identity U⟩ ⟨identity V⟩ g _ ≫ (properSupportIso s i U).hom =
      (properSupportIso s i V).hom ≫ MHSCat.ofHom (singularPull s i g) := by
  let : Nonempty (Compactification U) := ⟨identity U⟩
  let : Nonempty (Compactification V) := ⟨identity V⟩
  rw [← forgetSupport_proper, ← forgetSupport_proper, forgetSupport_natural]
