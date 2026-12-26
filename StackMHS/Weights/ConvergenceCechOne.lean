module

public import StackMHS.Weights.ConvergenceCechLow
public import StackMHS.Weights.ConvergenceCech
public import StackMHS.Weights.ConvergenceCellSimplicialOne

/-!
# Degree-one Čech kernels via path components

For any degree-one descent presentation U → X, the kernel of restriction
of ordinary singular H¹ from X to U is naturally the first cohomology of
the simplicial set of path components of the Čech nerve. This part uses no
smoothness of the source or of any fiber square. If the source is smooth
quasi-projective, the kernel is exactly W₀ H¹(X).
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Descent.SimplicialCell
open scoped Simplicial StackMHS.Betti

namespace StackMHS.Weights.CechPower

open MHSCat SimplicialTower HomologicalComplex

section Transport

variable {A B C B' C' : MHSCat.{0}} (u : A ⟶ B) (v : B ⟶ C)
  (e : B ≅ B') (d : C ≅ C') (w : B' ⟶ C')

private theorem exact_transport
    (hu : Function.Exact (hom u).toLinearMap (hom v).toLinearMap)
    (h : e.hom ≫ w = v ≫ d.hom) :
    Function.Exact (hom (u ≫ e.hom)).toLinearMap (hom w).toLinearMap := by
  let T := consecutive u v hu
  have hz : (u ≫ e.hom) ≫ w = 0 := by
    rw [Category.assoc, h, ← Category.assoc, (comp_eq_zero_iff u v).mpr hu.linearMap_comp_eq_zero,
      zero_comp]
  let S := ShortComplex.mk (u ≫ e.hom) w hz
  have he : T ≅ S := ShortComplex.isoMk (Iso.refl _) e d (Category.id_comp _) h
  exact (MHSCat.exact_iff S).mp (ShortComplex.exact_of_iso he (consecutive_exact u v hu))

end Transport

variable {K : Type} [Field K] (s : K →+* ℂ) (p q : Arrow (SchFT K))
  (hd : DescentAt s p 1) (hd' : DescentAt s q 1) (f : p ⟶ q)

/-- The zero-power comparison with singular cohomology of the source. -/
def vertexIso :
    (schemeFunctor s 1).obj (op (p.cechNerve _⦋0⦌)) ≅ (schemeCohomology s 1).obj (op p.left) :=
  ((schemeFunctor s 1).mapIso (zeroIso p.hom).op).symm ≪≫ singleIso s 1 p.left

theorem augmentation_vertexPull :
    augmentationMap s 1 p.augmentedCechNerve ≫ vertexPull s p.cechNerve =
      (schemeFunctor s 1).map p.hom.op ≫ ((schemeFunctor s 1).mapIso (zeroIso p.hom).op).hom := by
  let F := cellFunctor s 1
  have h : augmentationMap s 1 p.augmentedCechNerve ≫ vertexPull s p.cechNerve =
      (schemeFunctor s 1).map (p.augmentedCechNerve.hom.app (op ⦋0⦌)).op := by
    change F.map (augmentation p.augmentedCechNerve 2).op ≫
        F.map (incl p.augmentedCechNerve.left (show 0 ≤ 2 by decide)).op ≫
          F.map (Descent.SimplicialCell.zeroIso p.augmentedCechNerve.left).hom.op =
      F.map (Cell.singleMap (p.augmentedCechNerve.hom.app (op ⦋0⦌))).op
    rw [← Category.assoc, ← F.map_comp, ← op_comp, incl_augmentation,
      ← F.map_comp, ← op_comp, zeroIso_augmentation]
  have hz : (zeroIso p.hom).hom ≫ p.hom = p.augmentedCechNerve.hom.app (op ⦋0⦌) :=
    Descent.CechBaseChange.proj_comp p.hom (op ⦋0⦌) 0
  exact h.trans ((congrArg (fun g => (schemeFunctor s 1).map (Quiver.Hom.op g)) hz.symm).trans
    ((schemeFunctor s 1).map_comp p.hom.op (zeroIso p.hom).hom.op))

@[reassoc]
theorem realizationIso_vertex :
    (realizationIso s p 1 hd).hom ≫ (schemeCohomology s 1).map p.hom.op =
      vertexPull s p.cechNerve ≫ (vertexIso s p).hom := by
  let a := descentIso s 1 p.augmentedCechNerve hd
  let d := (schemeFunctor s 1).mapIso (zeroIso p.hom).op
  have h : a.hom ≫ vertexPull s p.cechNerve = (schemeFunctor s 1).map p.hom.op ≫ d.hom :=
    augmentation_vertexPull s p
  change (a.inv ≫ (singleIso s 1 p.right).hom) ≫ _ =
    vertexPull s p.cechNerve ≫ d.inv ≫ (singleIso s 1 p.left).hom
  erw [← cancel_epi a.hom, ← Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    h, Category.assoc, Iso.hom_inv_id_assoc, singleIso_natural]
  rfl

/-- The map from the alternating H⁰ row into H¹ of the base. -/
abbrev oneRowMap :
    (row s p.cechNerve 0).homology 1 ⟶ (schemeCohomology s 1).obj (op p.right) :=
  oneLift s p.cechNerve ≫ (realizationIso s p 1 hd).hom

instance : Mono (oneRowMap s p hd) := by
  let e : MHSCat.of (simplicialMHS s 1 p.cechNerve) ≅ (schemeCohomology s 1).obj (op p.right) :=
    realizationIso s p 1 hd
  exact inferInstanceAs (Mono (oneLift s p.cechNerve ≫ e.hom))

theorem oneRowMap_exact :
    Function.Exact (hom (oneRowMap s p hd)).toLinearMap (pullH ℚ (p.hom.an (Sp.pt s)) 1) :=
  exact_transport _ _ (realizationIso s p 1 hd) (vertexIso s p)
    ((schemeCohomology s 1).map p.hom.op) (oneLift_exact s p.cechNerve)
    (realizationIso_vertex s p hd)

@[reassoc]
theorem oneRowMap_naturality :
    homologyMap (rowPull s q.cechNerve 0 (Arrow.mapCechNerve f)) 1 ≫ oneRowMap s p hd =
      oneRowMap s q hd' ≫ (schemeCohomology s 1).map f.right.op := by
  have h := oneLift_naturality s q.cechNerve (Arrow.mapCechNerve f)
  have e := realizationIso_naturality s p q 1 hd hd' f
  unfold oneRowMap
  erw [← Category.assoc, h, Category.assoc, e, Category.assoc]

/-- The path-component complex computes the entire kernel, with no
smoothness assumption on any Čech power. -/
def oneKernelEquiv :
    (cochains s p).homology 1 ≃ₗ[ℚ] LinearMap.ker (pullH ℚ (p.hom.an (Sp.pt s)) 1) :=
  (componentHomologyIso s p.cechNerve 1).toLinearEquiv.trans
    ((LinearEquiv.ofInjective (hom (oneRowMap s p hd)).toLinearMap
      ((MHSCat.mono_iff_injective _).mp inferInstance)).trans
      (LinearEquiv.ofEq _ _ (oneRowMap_exact s p hd).linearMap_ker_eq.symm))

@[simp]
theorem oneKernelEquiv_apply (x : (cochains s p).homology 1) :
    (oneKernelEquiv s p hd x).val =
      (hom (oneRowMap s p hd)).toLinearMap ((componentHomologyIso s p.cechNerve 1).hom x) := rfl

/-- A morphism of degree-one descent presentations acts by the ordinary
pullback along its map on bases. -/
theorem oneKernelEquiv_naturality (x : (cochains s q).homology 1) :
    (oneKernelEquiv s p hd (homologyMap (pull s p q f) 1 x)).val =
      pullH ℚ (f.right.an (Sp.pt s)) 1 (oneKernelEquiv s q hd' x).val := by
  let F := MHSCat.forget.{0}
  have h : homologyMap (pull s p q f) 1 ≫
        (componentHomologyIso s p.cechNerve 1).hom ≫ F.map (oneRowMap s p hd) =
      (componentHomologyIso s q.cechNerve 1).hom ≫ F.map (oneRowMap s q hd') ≫
        F.map ((schemeCohomology s 1).map f.right.op) := by
    rw [← Category.assoc, componentHomologyIso_naturality, Category.assoc, ← F.map_comp,
      oneRowMap_naturality s p q hd hd' f, F.map_comp]
  exact ConcreteCategory.congr_hom h x

/-- When the source is smooth quasi-projective, already the first
cohomology of the components computes W₀ of the target. No assumptions
on positive Čech levels are needed. -/
def oneWeightZeroEquiv [Smooth p.left.π] [IsQuasiProjective p.left.π] :
    (cochains s p).homology 1 ≃ₗ[ℚ] (schemeMHS s 1 p.right).W 0 :=
  (oneKernelEquiv s p hd).trans (LinearEquiv.ofEq _ _ (ker_one s p hd))

theorem oneWeightZeroEquiv_naturality [Smooth p.left.π] [IsQuasiProjective p.left.π]
    [Smooth q.left.π] [IsQuasiProjective q.left.π] (x : (cochains s q).homology 1) :
    oneWeightZeroEquiv s p hd (homologyMap (pull s p q f) 1 x) =
      (schemePull s 1 f.right).weightMap 0 (oneWeightZeroEquiv s q hd' x) :=
  Subtype.ext (oneKernelEquiv_naturality s p q hd hd' f x)

section Smooth

variable [Surjective p.hom.hom] [Smooth p.hom.hom]

/-- No hypothesis on smoothness over the ground field is needed here. -/
def smoothOneKernelEquiv :
    (cochains s p).homology 1 ≃ₗ[ℚ] LinearMap.ker (pullH ℚ (p.hom.an (Sp.pt s)) 1) :=
  oneKernelEquiv s p (smooth_descent s p 1)

variable [Smooth p.left.π] [IsQuasiProjective p.left.π]
  [Smooth p.right.π] [IsQuasiProjective p.right.π]

/-- Smooth or étale descent between smooth quasi-projective schemes gives
an ordinary equalizer on H¹ in the category of mixed Hodge structures. -/
def smoothOneIsLimit : IsLimit (pullbackFork p.hom (schemeCohomology s 1)) :=
  oneIsLimit s p (smooth_descent s p 1)

/-- Explicit linear version on singular cohomology, with no grading. -/
theorem smoothOneLinear :
    Function.Injective (pullH ℚ (p.hom.an (Sp.pt s)) 1) ∧
    Function.Exact (pullH ℚ (p.hom.an (Sp.pt s)) 1)
      (pullH ℚ ((pullback.snd p.hom p.hom).an (Sp.pt s)) 1 -
        pullH ℚ ((pullback.fst p.hom p.hom).an (Sp.pt s)) 1) :=
  oneLinear s p (smooth_descent s p 1)

end Smooth

end StackMHS.Weights.CechPower
