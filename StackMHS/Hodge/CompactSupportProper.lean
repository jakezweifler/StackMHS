module

public import StackMHS.Hodge.CompactSupport
public import StackMHS.Geometry.CompactifiedExamples

/-!
# Proper schemes and the compactification convention

The closed complement of the identity compactification is empty.
The projection from relative cohomology is then an isomorphism in
mixed Hodge structures in every degree. This agrees with the canonical
comparison from every other compactification.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti

open Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    {X D : SchFT K} (u : D ⟶ X)

theorem empty_projection_bijective [IsEmpty D.X] :
    Function.Bijective (relativeProjection s i u).toLinearMap := by
  let : IsEmpty (D.pt (Sp.pt s)) := ⟨fun x => isEmptyElim x.val.support⟩
  refine ⟨?_, ?_⟩
  · have he := (relative_exact s (i - 1) u (show i - 1 + 1 = i by omega)).2.2
    refine (LinearMap.injective_iff_eq_zero_of_exact he).mpr (LinearMap.ext fun x => ?_)
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  · have he := (relative_exact s i u (j := i+1) rfl).1
    exact (LinearMap.surjective_iff_eq_zero_of_exact he).mpr
      (LinearMap.ext fun _ => Subsingleton.elim _ _)

variable (U : SchFT K) [IsProper U.π]

/-- Relative cohomology of the identity compactification is ordinary
singular cohomology with its geometric MHS. -/
def properPairIso :
    (identity U).supported s i ≅ MHSCat.of (singularMHS s i U) := by
  let : IsEmpty (identity U).boundary.X := identity_empty U
  let a := MHSCat.ofHom (relativeProjection s i (identity U).inclusion)
  have ha : IsIso a := (MHSCat.isIso_iff_bijective a).mpr
    (empty_projection_bijective s i (identity U).inclusion)
  exact @asIso _ _ _ _ a ha

/-- Identification for any proper model of a proper scheme. -/
def properModelIso (A : Compactification U) :
    A.supported s i ≅ MHSCat.of (singularMHS s i U) :=
  Compactification.compare s i A (identity U) ≪≫ properPairIso s i U

theorem properModelIso_natural {A B : Compactification U} (f : A ⟶ B) :
    pullIso s i f ≪≫ properModelIso s i U A = properModelIso s i U B := by
  rw [← compare_eq_pullIso s i f, properModelIso, ← Iso.trans_assoc, compare_trans]
  rfl

/-- The compactification convention agrees with ordinary cohomology
for proper schemes, independently of the model. -/
def properSupportIso :
    @compactSupport K _ _ s i U ⟨identity U⟩ ≅ MHSCat.of (singularMHS s i U) :=
  letI : Nonempty (Compactification U) := ⟨identity U⟩
  compactSupportIso s i U (identity U) ≪≫ properPairIso s i U

end StackMHS.Betti
