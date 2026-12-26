module

public import StackMHS.Weights.ConvergenceCriterion
public import StackMHS.Weights.ConvergenceCechPower
public import StackMHS.Hodge.SchemeDescent

/-!
# The weight-zero Čech comparison

For a smooth surjection with smooth quasi-projective source, W₀ of the
base's singular Betti cohomology is the cohomology of the ordinary
simplicial path components of the analytic Čech powers. The comparison
is natural in morphisms of covers. The application includes étale
surjections, and uses no smoothness or projectivity assumption on the
base beyond those implicit in the existence of the given cover.

This statement is for separated finite-type schemes over a field. A
comparison for a stack still needs descent for its atlas.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open scoped Simplicial

namespace StackMHS.Weights.CechPower

open SimplicialTower

variable {K : Type} [Field K] (s : K →+* ℂ) (p q : Arrow (SchFT K))

/-- The unnormalized simplicial complex of rational functions on the path
components of the analytic Čech powers. -/
abbrev cochains := componentCochains (Sp.pt s) p.cechNerve

/-- Restriction along the induced simplicial morphism. -/
abbrev pull (f : p ⟶ q) : cochains s q ⟶ cochains s p :=
  componentPull (Sp.pt s) (Arrow.mapCechNerve f)

variable [Geo.Mixed] [Surjective p.hom.hom] [Smooth p.hom.hom]
  [Smooth p.left.π] [IsQuasiProjective p.left.π]

/-- Comparison with the weight-zero part of the stable Čech nerve. -/
def nerveIso (n : ℕ) :
    (cochains s p).homology n ≅ MHSCat.forget.obj
      ((MHSCat.weight 0).obj ((simplicialFunctor s n).obj (op p.cechNerve))) :=
  componentWeightZeroIso s p.cechNerve
    (fun j _ => smooth p.hom j) (fun j _ => quasiProjective p.hom j)
    (Nat.lt_succ_self n)

/-- Comparison with the ordinary single-cell model on the base. -/
def schemeIso (n : ℕ) :
    (cochains s p).homology n ≅ MHSCat.forget.obj
      ((MHSCat.weight 0).obj ((schemeFunctor s n).obj (op p.right))) :=
  nerveIso s p n ≪≫ MHSCat.forget.mapIso ((MHSCat.weight 0).mapIso
    (cechIso s n p (Descent.SchemeDescent.an_localSections_smooth (Sp.pt s) p.hom)).symm)

/-- The actual W₀ of the singular group on the base. -/
def singularIso (n : ℕ) :
    (cochains s p).homology n ≅ MHSCat.forget.obj
      ((MHSCat.weight 0).obj (MHSCat.of (singularMHS s n p.right))) :=
  schemeIso s p n ≪≫ MHSCat.forget.mapIso ((MHSCat.weight 0).mapIso (singleIso s n p.right))

/-- In particular this applies to an étale surjection from a smooth
quasi-projective scheme. -/
def singularEquiv (n : ℕ) :
    (cochains s p).homology n ≃ₗ[ℚ] (singularMHS s n p.right).W 0 :=
  (singularIso s p n).toLinearEquiv

/-- H⁰ of the component complex is the rational functions on the path
components of the base itself. -/
def zeroEquiv :
    (cochains s p).homology 0 ≃ₗ[ℚ] (ZerothHomotopy (p.right.pt (Sp.pt s)) → ℚ) :=
  have h : ((schemeFunctor s 0).obj (op p.right)).str.IsPure 0 := by
    change (cellMHS (Cell.single p.right) s 0).IsPure 0
    rw [scheme_zero_eq]
    exact singleH0_pure _ _
  ((schemeIso s p 0 ≪≫ MHSCat.forget.mapIso (MHSCat.pureWeightIso h).symm) ≪≫
    (componentNatIso s).app (op p.right)).toLinearEquiv

/-- If the base is itself smooth quasi-projective, the positive cohomology
of this simplicial set of components vanishes. -/
theorem isZero_positive [Smooth p.right.π] [IsQuasiProjective p.right.π]
    (n : ℕ) (hn : 0 < n) : IsZero ((cochains s p).homology n) := by
  have h : IsZero ((MHSCat.weight 0).obj ((schemeFunctor s n).obj (op p.right))) :=
    (MHSCat.isZero_weight_iff _ _).mpr (smoothQuasiProjective_lower s n p.right 0 (by omega))
  exact (MHSCat.forget.map_isZero h).of_iso (schemeIso s p n)

theorem exactAt_positive [Smooth p.right.π] [IsQuasiProjective p.right.π]
    (n : ℕ) (hn : 0 < n) : (cochains s p).ExactAt n :=
  ((cochains s p).exactAt_iff_isZero_homology n).mpr (isZero_positive s p n hn)

variable [Surjective q.hom.hom] [Smooth q.hom.hom]
  [Smooth q.left.π] [IsQuasiProjective q.left.π] (f : p ⟶ q)

omit [Surjective p.hom.hom] [Surjective q.hom.hom] in
@[reassoc]
theorem nerveIso_naturality (n : ℕ) :
    HomologicalComplex.homologyMap (pull s p q f) n ≫ (nerveIso s p n).hom =
      (nerveIso s q n).hom ≫ MHSCat.forget.map ((MHSCat.weight 0).map
        ((simplicialFunctor s n).map (Arrow.mapCechNerve f).op)) :=
  componentWeightZeroIso_naturality s (Arrow.mapCechNerve f)
    (fun j _ => smooth q.hom j) (fun j _ => smooth p.hom j)
    (fun j _ => quasiProjective q.hom j) (fun j _ => quasiProjective p.hom j)
    (Nat.lt_succ_self n)

@[reassoc]
theorem schemeIso_naturality (n : ℕ) :
    HomologicalComplex.homologyMap (pull s p q f) n ≫ (schemeIso s p n).hom =
      (schemeIso s q n).hom ≫ MHSCat.forget.map ((MHSCat.weight 0).map
        ((schemeFunctor s n).map f.right.op)) := by
  let hp := Descent.SchemeDescent.an_localSections_smooth (Sp.pt s) p.hom
  let hq := Descent.SchemeDescent.an_localSections_smooth (Sp.pt s) q.hom
  have e : (simplicialFunctor s n).map (Arrow.mapCechNerve f).op ≫ (cechIso s n p hp).inv =
      (cechIso s n q hq).inv ≫ (schemeFunctor s n).map f.right.op := by
    rw [← cancel_epi (cechIso s n q hq).hom, ← Category.assoc, cechIso_natural s n p q hp hq f,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  simp only [schemeIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [nerveIso_naturality_assoc, ← MHSCat.forget.map_comp, ← MHSCat.forget.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, e]

@[reassoc]
theorem singularIso_naturality (n : ℕ) :
    HomologicalComplex.homologyMap (pull s p q f) n ≫ (singularIso s p n).hom =
      (singularIso s q n).hom ≫ MHSCat.forget.map ((MHSCat.weight 0).map
        (MHSCat.ofHom (singularPull s n f.right))) := by
  have e : (schemeFunctor s n).map f.right.op ≫ (singleIso s n p.right).hom =
      (singleIso s n q.right).hom ≫ MHSCat.ofHom (singularPull s n f.right) :=
    MHSCat.hom_ext (LinearMap.ext (Cell.singleB_pullB (Sp.pt s) ℚ n f.right))
  simp only [singularIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [schemeIso_naturality_assoc, ← MHSCat.forget.map_comp, ← MHSCat.forget.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, e]

theorem singularEquiv_naturality (n : ℕ) (x : (cochains s q).homology n) :
    singularEquiv s p n (HomologicalComplex.homologyMap (pull s p q f) n x) =
      (singularPull s n f.right).weightMap 0 (singularEquiv s q n x) :=
  ConcreteCategory.congr_hom (singularIso_naturality s p q f n) x

/-- Compare any two covers over isomorphic bases on component cohomology.
No choice of a map of the covering objects is needed. -/
def transfer (a : p.right ≅ q.right) (n : ℕ) :
    (cochains s q).homology n ≅ (cochains s p).homology n :=
  schemeIso s q n ≪≫
    MHSCat.forget.mapIso ((MHSCat.weight 0).mapIso ((schemeFunctor s n).mapIso a.op)) ≪≫
      (schemeIso s p n).symm

theorem transfer_refl (n : ℕ) : transfer s p p (Iso.refl _) n = Iso.refl _ := by
  ext : 1
  simp [transfer]

/-- Cocycle law for the change of cover. -/
theorem transfer_trans (r : Arrow (SchFT K)) [Surjective r.hom.hom] [Smooth r.hom.hom]
    [Smooth r.left.π] [IsQuasiProjective r.left.π]
    (a : p.right ≅ q.right) (b : q.right ≅ r.right) (n : ℕ) :
    transfer s q r b n ≪≫ transfer s p q a n = transfer s p r (a ≪≫ b) n := by
  ext : 1
  simp [transfer]

/-- The map induced by any refinement agrees with the canonical transfer. -/
theorem transfer_hom (a : p.right ≅ q.right) (h : f.right = a.hom) (n : ℕ) :
    (transfer s p q a n).hom = HomologicalComplex.homologyMap (pull s p q f) n := by
  apply (cancel_mono (schemeIso s p n).hom).mp
  rw [schemeIso_naturality, h]
  simp [transfer]

/-- In fact arbitrary maps over the same base morphism agree on cohomology. -/
theorem homologyMap_eq_of_right_eq (g : p ⟶ q) (h : f.right = g.right) (n : ℕ) :
    HomologicalComplex.homologyMap (pull s p q f) n =
      HomologicalComplex.homologyMap (pull s p q g) n := by
  apply (cancel_mono (schemeIso s p n).hom).mp
  rw [schemeIso_naturality, schemeIso_naturality, h]

/-- A map of covers over an isomorphism induces a quasi-isomorphism on the
ordinary complexes of components. -/
theorem quasiIso_pull [IsIso f.right] : QuasiIso (pull s p q f) where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_isIso_homologyMap, ← transfer_hom s p q f (asIso f.right) rfl n]
    infer_instance

end StackMHS.Weights.CechPower
