module

public import StackMHS.Weights.ConvergenceCechKernel
public import StackMHS.Weights.ConvergenceCellSimplicialLow

/-!
# The alternating complex of grᵂ₁ H¹ on a Čech nerve

Its n-th cohomology computes grᵂ₁ Hⁿ⁺¹ of the target if the Čech powers
through n+2 are smooth quasi-projective and rational descent holds in
degree n+1. This is functorial in maps of covers. For a smooth surjection
with smooth quasi-projective source these hypotheses follow automatically.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent
open scoped Simplicial

namespace StackMHS.Weights.CechPower

open MHSCat SimplicialTower HomologicalComplex

variable {K : Type} [Field K] (s : K →+* ℂ) (p q : Arrow (SchFT K)) (n : ℕ)

/-- A descent comparison from the nerve to ordinary singular cohomology. -/
def realizationIso (hd : DescentAt s p n) :
    (simplicialCohomology s n).obj (op p.cechNerve) ≅
      (schemeCohomology s n).obj (op p.right) :=
  (descentIso s n p.augmentedCechNerve hd).symm ≪≫ singleIso s n p.right

@[reassoc]
theorem realizationIso_naturality (hd : DescentAt s p n) (hd' : DescentAt s q n)
    (f : p ⟶ q) :
    (simplicialCohomology s n).map (Arrow.mapCechNerve f).op ≫ (realizationIso s p n hd).hom =
      (realizationIso s q n hd').hom ≫ (schemeCohomology s n).map f.right.op := by
  let ep := descentIso s n p.augmentedCechNerve hd
  let eq := descentIso s n q.augmentedCechNerve hd'
  have h : eq.hom ≫ (simplicialCohomology s n).map (Arrow.mapCechNerve f).op =
      (schemeFunctor s n).map f.right.op ≫ ep.hom :=
    augmentationMap_natural s n (Arrow.mapAugmentedCechNerve f)
  change _ ≫ ep.inv ≫ (singleIso s n p.right).hom =
    (eq.inv ≫ (singleIso s n q.right).hom) ≫ _
  erw [← cancel_epi eq.hom, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, Iso.hom_inv_id_assoc, singleIso_natural]
  rfl

/-- The alternating complex with entries grᵂ₁ H¹ of the individual powers. -/
abbrev oneCochains := gradedRow s p.cechNerve 1 1

abbrev onePull (f : p ⟶ q) : oneCochains s q ⟶ oneCochains s p :=
  gradedRowPull s q.cechNerve 1 1 (Arrow.mapCechNerve f)

private theorem compare_trans {A A' B B' C C' : MHSCat.{0}}
    (e : A ≅ B) (e' : A' ≅ B') (d : B ≅ C) (d' : B' ≅ C')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (ha : a ≫ e'.hom = e.hom ≫ b) (hb : b ≫ d'.hom = d.hom ≫ c) :
    a ≫ (e' ≪≫ d').hom = (e ≪≫ d).hom ≫ c := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ha, Category.assoc, hb, Category.assoc]

section Comparison

variable (sm : ∀ j : ℕ, j ≤ n + 2 → Smooth (p.cechNerve _⦋j⦌).π)
  (qp : ∀ j : ℕ, j ≤ n + 2 → IsQuasiProjective (p.cechNerve _⦋j⦌).π)
  (hd : DescentAt s p (n + 1))
  (sm' : ∀ j : ℕ, j ≤ n + 2 → Smooth (q.cechNerve _⦋j⦌).π)
  (qp' : ∀ j : ℕ, j ≤ n + 2 → IsQuasiProjective (q.cechNerve _⦋j⦌).π)
  (hd' : DescentAt s q (n + 1))

/-- The first weight grade in positive degrees. -/
def grOneIso :
    (oneCochains s p).homology n ≅ (singularGrade s (n + 1) 1).obj (op p.right) :=
  lowGrWeightIso s p.cechNerve sm qp (Nat.lt_succ_self (n + 1)) 1 le_rfl (by omega) ≪≫
    (grWeight 1).mapIso (realizationIso s p (n + 1) hd)

@[reassoc]
theorem grOneIso_naturality (f : p ⟶ q) :
    homologyMap (onePull s p q f) n ≫ (grOneIso s p n sm qp hd).hom =
      (grOneIso s q n sm' qp' hd').hom ≫ (singularGrade s (n + 1) 1).map f.right.op := by
  let u := (simplicialCohomology s (n + 1 : ℕ)).map (Arrow.mapCechNerve f).op
  have e := lowGrWeightIso_naturality s q.cechNerve sm' qp' sm qp
    (Nat.lt_succ_self (n + 1)) 1 le_rfl (by omega) (Arrow.mapCechNerve f)
  have h : (grWeight 1).map u ≫ ((grWeight 1).mapIso (realizationIso s p (n + 1) hd)).hom =
      ((grWeight 1).mapIso (realizationIso s q (n + 1) hd')).hom ≫
        (singularGrade s (n + 1) 1).map f.right.op :=
    ((grWeight 1).map_comp _ _).symm.trans ((congrArg (grWeight 1).map
      (realizationIso_naturality s p q (n + 1) hd hd' f)).trans ((grWeight 1).map_comp _ _))
  exact compare_trans _ _ _ _ _ _ _ e h

include sm qp hd in
/-- Smooth quasi-projective base removes weight one in total degree above one. -/
theorem oneCochains_isZero [Smooth p.right.π] [IsQuasiProjective p.right.π] (hn : 0 < n) :
    IsZero ((oneCochains s p).homology n) := by
  have hz : IsZero ((grWeight 1).obj (MHSCat.of (schemeMHS s (n + 1 : ℕ) p.right))) := by
    rw [isZero_grWeight_iff]
    exact (scheme_smooth_lower s (n + 1 : ℕ) p.right 1 (by omega)).trans
      (scheme_smooth_lower s (n + 1 : ℕ) p.right (1 - 1) (by omega)).symm
  exact hz.of_iso (grOneIso s p n sm qp hd)

end Comparison

variable [Surjective p.hom.hom] [Smooth p.hom.hom]

theorem smooth_descent : DescentAt s p n :=
  SchemeDescent.bijective_of_smooth (Sp.pt s) ℚ n _ p (Iso.refl _)

variable [Smooth p.left.π] [IsQuasiProjective p.left.π]

/-- Smooth surjections with smooth quasi-projective source need no
additional comparison or level hypotheses. -/
def smoothGrOneIso :
    (oneCochains s p).homology n ≅ (singularGrade s (n + 1) 1).obj (op p.right) :=
  grOneIso s p n (fun j _ => smooth p.hom j) (fun j _ => quasiProjective p.hom j)
    (smooth_descent s p _)

theorem oneCochains_exactAt [Smooth p.right.π] [IsQuasiProjective p.right.π] (hn : 0 < n) :
    (oneCochains s p).ExactAt n :=
  ((oneCochains s p).exactAt_iff_isZero_homology n).mpr
    (oneCochains_isZero s p n (fun j _ => smooth p.hom j) (fun j _ => quasiProjective p.hom j)
      (smooth_descent s p _) hn)

variable [Surjective q.hom.hom] [Smooth q.hom.hom] [Smooth q.left.π]
  [IsQuasiProjective q.left.π] (f : p ⟶ q)

@[reassoc]
theorem smoothGrOneIso_naturality :
    homologyMap (onePull s p q f) n ≫ (smoothGrOneIso s p n).hom =
      (smoothGrOneIso s q n).hom ≫ (singularGrade s (n + 1) 1).map f.right.op :=
  grOneIso_naturality s p q n _ _ _ _ _ _ f

/-- A refinement over an isomorphism of bases is a quasi-isomorphism. -/
theorem onePull_quasiIso [IsIso f.right] : QuasiIso (onePull s p q f) where
  quasiIsoAt j := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    rw [← Category.comp_id (homologyMap (onePull s p q f) j),
      ← (smoothGrOneIso s p j).hom_inv_id, ← Category.assoc, smoothGrOneIso_naturality]
    infer_instance

end StackMHS.Weights.CechPower
