module

import StackMHS.Hodge.Classical

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open StackMHS
open scoped StackMHS.Betti

universe u

noncomputable section

#check @HsingQ
#check @Singular.singularCohomologyFunctor
#check @Singular.cohomEquiv_natural
#check @Singular.bettiEquiv_natural
#check @Singular.constantSheafEquiv
#check @Singular.fiberSheafEquiv
#check @StackMHS.Betti.classicalSheaf
#check @StackMHS.Betti.classicalMHS
#check @StackMHS.Betti.classicalRepresentableIso

-- This must work for an arbitrary topological space, with no finiteness input.
example (X : TopCat.{0}) (k : ℕ) :
    HsingQ X k ≃ₗ[ℚ] OAI.NumberTheory.Transcendence.Betti.cohom ℚ X k :=
  Singular.cohomEquiv X k

-- In degree zero the incoming differential on the Betti side has source degree −1.
example {X Y : TopCat.{0}} (f : X ⟶ Y) (x : HsingQ Y 0) :
    Singular.cohomEquiv X 0 (Singular.pull f 0 x) =
      OAI.NumberTheory.Transcendence.Betti.pullH ℚ f.hom 0 (Singular.cohomEquiv Y 0 x) :=
  Singular.cohomEquiv_natural f 0 x

example (X : TopCat.{u}) {Y : Type} [TopologicalSpace Y] (e : X ≃ₜ Y) (n : ℕ) :
    HsingQ X n ≃ₗ[ℚ] OAI.NumberTheory.Transcendence.Betti.cohom ℚ Y n :=
  Singular.bettiEquiv e n

example (X : SchFT ℂ) (k : ℕ) :
    MHS (HsingQ (TopCat.of (X.pt (Sp.pt (RingHom.id ℂ)))) k) :=
  StackMHS.Betti.classicalMHS (RingHom.id ℂ) k X

example {X Y : SchFT ℂ} (f : X ⟶ Y) (n : ℕ) :
    (StackMHS.Betti.classicalPull (RingHom.id ℂ) n f).toLinearMap =
      (Singular.pull (TopCat.ofHom (f.an (Sp.pt (RingHom.id ℂ)))) n).hom := rfl

#print axioms Singular.singularCohomologyPullback_comp
#print axioms Singular.singularDegreewiseContinuousFunctionIso_coboundary
#print axioms Singular.singularDegreewiseContinuousFunctionIso_pullback
#print axioms Singular.simplexHomeo_face
#print axioms CochainComparison.equiv_natural
#print axioms Singular.bettiEquiv
#print axioms Singular.cohomEquiv
#print axioms Singular.bettiEquiv_natural
#print axioms Singular.cohomEquiv_natural
#print axioms StackMHS.Betti.finiteHsingQ
#print axioms Singular.constantSheafEquiv
#print axioms Singular.constantSheafEquiv_natural
#print axioms Singular.fiberSheafEquiv
#print axioms Singular.fiberSheafEquiv_natural
#print axioms StackMHS.Betti.classicalSheaf
#print axioms StackMHS.Betti.classicalSheaf_single
#print axioms StackMHS.Betti.classicalSheaf_natural
#print axioms StackMHS.Betti.classicalMHS
#print axioms StackMHS.Betti.classical_pure
#print axioms StackMHS.Betti.classicalPull_linear
#print axioms StackMHS.Betti.classicalNatIso
#print axioms StackMHS.Betti.classicalRepresentableIso
