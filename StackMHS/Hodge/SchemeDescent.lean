module

public import StackMHS.Hodge.Augmented
public import StackMHS.Hodge.Singular
public import StackMHS.Descent.Scheme

/-!
# Čech descent for the geometric mixed Hodge structure

A surjective smooth or étale morphism of separated finite-type schemes
induces a Čech comparison which is an isomorphism in MHSCat. Its underlying
linear map is pullback from the singular cohomology of the base. Transfers
between two such nerves agree with any map of covers over the specified
base isomorphism. In particular they satisfy the cocycle relation.

This concerns scheme covers. Presentations of a stack require their own
comparison of the two nerves over the stack.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialBetti

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    (p q r : Arrow (SchFT K))

/-- The Čech nerve comparison for a cover with local sections on complex points. -/
def cechIso (hp : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map p.hom)) :
    (schemeFunctor s i).obj (op p.right) ≅ (simplicialFunctor s i).obj (op p.cechNerve) :=
  descentIso s i p.augmentedCechNerve
    (SchemeDescent.bijective_of_cech (Sp.pt s) ℚ i _ p (Iso.refl _) hp)

/-- The same isomorphism with ordinary singular cohomology as source. -/
def singularCechIso (hp : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map p.hom)) :
    MHSCat.of (singularMHS s i p.right) ≅ (simplicialFunctor s i).obj (op p.cechNerve) :=
  (singleIso s i p.right).symm ≪≫ cechIso s i p hp

theorem singularCechIso_hom
    (hp : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map p.hom)) :
    (MHSCat.hom (singularCechIso s i p hp).hom).toLinearMap =
      comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i p.augmentedCechNerve := by
  let M := cellMHS (Cell.single p.right) s i
  let e := Cell.singleB (Sp.pt s) ℚ i p.right
  apply LinearMap.ext
  intro x
  exact congrArg (MHSCat.hom (augmentationMap s i p.augmentedCechNerve))
    (M.transportFrom_apply e x)

/-- Čech descent for the étale topology on separated finite-type schemes. -/
def etaleCechIso [Surjective p.hom.hom] [Etale p.hom.hom] :
    MHSCat.of (singularMHS s i p.right) ≅ (simplicialFunctor s i).obj (op p.cechNerve) :=
  singularCechIso s i p (SchemeDescent.an_localSections_etale (Sp.pt s) p.hom)

/-- Smooth surjections also give descent in every integer degree. -/
def smoothCechIso [Surjective p.hom.hom] [Smooth p.hom.hom] :
    MHSCat.of (singularMHS s i p.right) ≅ (simplicialFunctor s i).obj (op p.cechNerve) :=
  singularCechIso s i p (SchemeDescent.an_localSections_smooth (Sp.pt s) p.hom)

variable (hp : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map p.hom))
    (hq : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map q.hom))
    (hr : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map r.hom))

include hp hq in
theorem cechIso_natural (f : p ⟶ q) :
    (cechIso s i q hq).hom ≫ (simplicialFunctor s i).map (Arrow.mapCechNerve f).op =
      (schemeFunctor s i).map f.right.op ≫ (cechIso s i p hp).hom :=
  augmentationMap_natural s i (Arrow.mapAugmentedCechNerve f)

/-- Canonical contravariant change of Čech cover across an isomorphism of bases. -/
def cechTransfer (a : p.right ≅ q.right)
    (hp : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map p.hom))
    (hq : CechZero.HasLocalSections ((SFT.anFunctor (Sp.pt s)).map q.hom)) :
    (simplicialFunctor s i).obj (op q.cechNerve) ≅
      (simplicialFunctor s i).obj (op p.cechNerve) :=
  (cechIso s i q hq).symm ≪≫ (schemeFunctor s i).mapIso a.op ≪≫ cechIso s i p hp

theorem cechTransfer_refl :
    cechTransfer s i p p (Iso.refl _) hp hp = Iso.refl _ := by
  ext1
  simp [cechTransfer]

theorem cechTransfer_trans (a : p.right ≅ q.right) (b : q.right ≅ r.right) :
    cechTransfer s i q r b hq hr ≪≫ cechTransfer s i p q a hp hq =
      cechTransfer s i p r (a ≪≫ b) hp hr := by
  ext1
  simp [cechTransfer]

/-- In particular, two maps with the same base isomorphism induce the
same cohomology map, independently of the chosen refinement. -/
theorem cechTransfer_hom (a : p.right ≅ q.right) (f : p ⟶ q) (h : f.right = a.hom) :
    (cechTransfer s i p q a hp hq).hom =
      (simplicialFunctor s i).map (Arrow.mapCechNerve f).op := by
  apply (cancel_epi (cechIso s i q hq).hom).mp
  rw [cechIso_natural s i p q hp hq f, h]
  exact (cechIso s i q hq).hom_inv_id_assoc _

end StackMHS.Betti
