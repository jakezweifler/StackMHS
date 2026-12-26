module

public import StackMHS.Geometry.CompactifiedPair
public import StackMHS.Hodge.Relative

/-!
# Compact supports via a proper pair

Use the convention H_c^i(U) = H^i(X,D), for any schematically dense
open immersion of U into a proper X with closed complement D. Proper
excision and common refinement show that this convention is independent
of the compactification, canonically in mixed Hodge structures. We obtain
comparison with every choice, compatible with all transition maps.

Comparison with a construction by singular cochains with support in
compact sets is a distinct topological theorem. No such comparison is
assumed below.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS.Compactification

open StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] {U : SchFT K}
    (s : K →+* ℂ) (i : ℤ)

/-- Relative singular cohomology of the ambient space modulo its boundary. -/
def supported (A : Compactification U) : MHSCat.{0} :=
  MHSCat.of (relativeMHS s i A.inclusion)

def supportedFunctor (U : SchFT K) : (Compactification U)ᵒᵖ ⥤ MHSCat.{0} :=
  (pairFunctor U).op ⋙ relativeFunctor s i

variable {A B C D : Compactification U}

/-- Every comparison is invertible by proper excision. -/
instance supported_isIso (f : A ⟶ B) : IsIso ((supportedFunctor s i U).map f.op) :=
  relativeProper_isIso s i A.inclusion B.inclusion f.map f.boundaryMap
    f.boundary_comm f.properExcision f.preimage_boundary.le

def pullIso (f : A ⟶ B) : B.supported s i ≅ A.supported s i :=
  @asIso _ _ _ _ ((supportedFunctor s i U).map f.op) (supported_isIso s i f)

theorem pullIso_comp (f : A ⟶ B) (g : B ⟶ C) :
    pullIso s i (f ≫ g) = pullIso s i g ≪≫ pullIso s i f :=
  Iso.ext ((supportedFunctor s i U).map_comp g.op f.op)

@[simp] theorem pullIso_id (A : Compactification U) :
    pullIso s i (𝟙 A) = Iso.refl _ :=
  Iso.ext ((supportedFunctor s i U).map_id (op A))

/-- Compare two compactifications through their common refinement. -/
def compare (A B : Compactification U) : A.supported s i ≅ B.supported s i :=
  pullIso s i (first A B) ≪≫ (pullIso s i (second A B)).symm

/-- The comparison agrees with the one from *every* common refinement.
Use a second common refinement to compare the two spans. -/
theorem compare_pullIso (f : C ⟶ A) (g : C ⟶ B) :
    compare s i A B ≪≫ pullIso s i g = pullIso s i f := by
  let a := first C (common A B)
  let b := second C (common A B)
  have hf : a ≫ f = b ≫ first A B := Subsingleton.elim _ _
  have hg : a ≫ g = b ≫ second A B := Subsingleton.elim _ _
  have aux : (compare s i A B ≪≫ pullIso s i g) ≪≫ pullIso s i a =
      pullIso s i f ≪≫ pullIso s i a := by
    rw [Iso.trans_assoc, ← pullIso_comp, ← pullIso_comp, hf, hg,
      pullIso_comp, pullIso_comp]
    simp [compare]
  exact Iso.ext ((cancel_mono (pullIso s i a).hom).mp (congrArg Iso.hom aux))

theorem compare_eq_pullIso (f : A ⟶ B) : compare s i B A = pullIso s i f := by
  simpa using compare_pullIso s i f (𝟙 A)

@[simp] theorem compare_refl (A : Compactification U) : compare s i A A = Iso.refl _ := by
  rw [compare_eq_pullIso s i (𝟙 A), pullIso_id]

theorem compare_trans (A B C : Compactification U) :
    compare s i A B ≪≫ compare s i B C = compare s i A C := by
  let a := first (common A B) C ≫ first A B
  let b := first (common A B) C ≫ second A B
  let c := second (common A B) C
  have aux : (compare s i A B ≪≫ compare s i B C) ≪≫ pullIso s i c =
      compare s i A C ≪≫ pullIso s i c := by
    rw [Iso.trans_assoc, compare_pullIso s i b c, compare_pullIso s i a b,
      compare_pullIso s i a c]
  exact Iso.ext ((cancel_mono (pullIso s i c).hom).mp (congrArg Iso.hom aux))

@[simp] theorem compare_symm (A B : Compactification U) :
    (compare s i A B).symm = compare s i B A := by
  apply Iso.ext
  apply (cancel_epi (compare s i A B).hom).mp
  rw [Iso.symm_hom, Iso.hom_inv_id, ← Iso.trans_hom, compare_trans, compare_refl, Iso.refl_hom]

end StackMHS.Compactification

namespace StackMHS.Betti

open Compactification

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ) (U : SchFT K)
    [Nonempty (Compactification U)]

/-- Compactly supported cohomology in the compactification model. -/
def compactSupport : MHSCat.{0} := (Classical.arbitrary (Compactification U)).supported s i

/-- The canonical identification with cohomology of any compactified pair. -/
def compactSupportIso (A : Compactification U) : compactSupport s i U ≅ A.supported s i :=
  Compactification.compare s i _ A

theorem compactSupportIso_natural {A B : Compactification U} (f : A ⟶ B) :
    compactSupportIso s i U B ≪≫ pullIso s i f = compactSupportIso s i U A := by
  rw [← compare_eq_pullIso s i f]
  exact compare_trans s i _ _ _

end StackMHS.Betti
