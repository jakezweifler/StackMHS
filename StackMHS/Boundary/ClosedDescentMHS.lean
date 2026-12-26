module

public import StackMHS.Boundary.ClosedDescent
public import StackMHS.Hodge.Augmented
public import StackMHS.Hodge.Singular
public import StackMHS.Weights.ConvergenceCellSimplicialNaturality

/-!
# Weight zero via the Čech nerve of a finite closed cover

Closed descent upgrades to an isomorphism of MHS without smoothness
requirements. For smooth quasi-projective levels of the nerve, the
bottom-row computation then identifies functions on the path components
of the Čech powers as the complex computing weight zero on the union.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Descent StackMHS.Descent.SimplicialBetti StackMHS.Betti
open StackMHS.Weights.SimplicialTower
open scoped Simplicial StackMHS.Betti

namespace StackMHS.Boundary.ClosedFamily

variable {K : Type} [Field K] {Z Z' : SchFT K} {ι ι' : Type} [Finite ι] [Finite ι']
  (D : ClosedFamily Z ι) (D' : ClosedFamily Z' ι') (s : K →+* ℂ)

/-- The unnormalized cochains of the simplicial set of path components
of the closed cover. -/
abbrev cochains := componentCochains (Sp.pt s) D.arrow.cechNerve

variable [Geo.Mixed] (i : ℤ)

/-- The Čech pullback in mixed Hodge structures. -/
def schemeIso :
    (schemeFunctor s i).obj (op Z) ≅ (simplicialFunctor s i).obj (op D.arrow.cechNerve) :=
  descentIso s i D.arrow.augmentedCechNerve (D.bijective_comparison (Sp.pt s) ℚ i)

/-- Descent directly from the MHS on the singular group of the union. -/
def singularIso :
    MHSCat.of (singularMHS s i Z) ≅ (simplicialFunctor s i).obj (op D.arrow.cechNerve) :=
  (singleIso s i Z).symm ≪≫ D.schemeIso s i

theorem singularIso_hom :
    (MHSCat.hom (D.singularIso s i).hom).toLinearMap = (D.cechEquiv (Sp.pt s) ℚ i).toLinearMap := by
  let M := cellMHS (Cell.single Z) s i
  apply LinearMap.ext
  intro x
  exact congrArg (MHSCat.hom (augmentationMap s i D.arrow.augmentedCechNerve))
    (M.transportFrom_apply (Cell.singleB (Sp.pt s) ℚ i Z) x)

@[reassoc] theorem schemeIso_naturality (f : D.arrow ⟶ D'.arrow) :
    (D'.schemeIso s i).hom ≫ (simplicialFunctor s i).map (Arrow.mapCechNerve f).op =
      (schemeFunctor s i).map f.right.op ≫ (D.schemeIso s i).hom :=
  augmentationMap_natural s i (Arrow.mapAugmentedCechNerve f)

@[reassoc] theorem singularIso_naturality (f : D.arrow ⟶ D'.arrow) :
    (D'.singularIso s i).hom ≫ (simplicialFunctor s i).map (Arrow.mapCechNerve f).op =
      MHSCat.ofHom (singularPull s i f.right) ≫ (D.singularIso s i).hom := by
  have h : (schemeFunctor s i).map f.right.op ≫ (singleIso s i Z).hom =
      (singleIso s i Z').hom ≫ MHSCat.ofHom (singularPull s i f.right) :=
    MHSCat.hom_ext (LinearMap.ext (Cell.singleB_pullB (Sp.pt s) ℚ i f.right))
  simp only [singularIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [schemeIso_naturality, ← cancel_epi (singleIso s i Z').hom,
    Iso.hom_inv_id_assoc, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_assoc]

section Components

variable (n : ℕ) (sm : ∀ p : ℕ, p ≤ n + 1 → Smooth (D.arrow.cechNerve _⦋p⦌).π)
  (qp : ∀ p : ℕ, p ≤ n + 1 → IsQuasiProjective (D.arrow.cechNerve _⦋p⦌).π)

/-- The finite closed cover computes weight zero as soon as its Čech powers
through n+1 are smooth quasi-projective. -/
def componentIso : (D.cochains s).homology n ≅
    MHSCat.forget.obj ((MHSCat.weight 0).obj (MHSCat.of (singularMHS s n Z))) :=
  componentWeightZeroIso s D.arrow.cechNerve sm qp (Nat.lt_succ_self n) ≪≫
    MHSCat.forget.mapIso ((MHSCat.weight 0).mapIso (D.singularIso s n).symm)

def componentEquiv : (D.cochains s).homology n ≃ₗ[ℚ] (singularMHS s n Z).W 0 :=
  (D.componentIso s n sm qp).toLinearEquiv

variable (sm' : ∀ p : ℕ, p ≤ n + 1 → Smooth (D'.arrow.cechNerve _⦋p⦌).π)
  (qp' : ∀ p : ℕ, p ≤ n + 1 → IsQuasiProjective (D'.arrow.cechNerve _⦋p⦌).π)

@[reassoc] theorem componentIso_naturality (f : D.arrow ⟶ D'.arrow) :
    HomologicalComplex.homologyMap (componentPull (Sp.pt s) (Arrow.mapCechNerve f)) n ≫
      (D.componentIso s n sm qp).hom =
      (D'.componentIso s n sm' qp').hom ≫ MHSCat.forget.map
        ((MHSCat.weight 0).map (MHSCat.ofHom (singularPull s n f.right))) := by
  have h : (simplicialFunctor s n).map (Arrow.mapCechNerve f).op ≫ (D.singularIso s n).inv =
      (D'.singularIso s n).inv ≫ MHSCat.ofHom (singularPull s n f.right) := by
    rw [← cancel_epi (D'.singularIso s n).hom, ← Category.assoc,
      singularIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  simp only [componentIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
  rw [componentWeightZeroIso_naturality_assoc s (Arrow.mapCechNerve f) sm' sm qp' qp
      (Nat.lt_succ_self n), ← MHSCat.forget.map_comp, ← MHSCat.forget.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, h]

theorem componentEquiv_naturality (f : D.arrow ⟶ D'.arrow) (x : (D'.cochains s).homology n) :
    D.componentEquiv s n sm qp
      (HomologicalComplex.homologyMap (componentPull (Sp.pt s) (Arrow.mapCechNerve f)) n x) =
      (singularPull s n f.right).weightMap 0 (D'.componentEquiv s n sm' qp' x) :=
  ConcreteCategory.congr_hom (D.componentIso_naturality D' s n sm qp sm' qp' f) x

end Components

end StackMHS.Boundary.ClosedFamily
