module

public import StackMHS.Boundary.CechTuples
public import StackMHS.Boundary.CochainQuotient
public import StackMHS.Boundary.PairComparison
public import StackMHS.Descent.Equalizer

/-!
# Augmented Čech cochains and relative weight zero

In degrees zero and one we identify the augmentation with the actual
restriction from the ambient scheme to the union. Simultaneous pullback to
the vertices identifies degree-zero singular cohomology with vertex
cocycles by closed Čech descent. This step needs no smoothness. Higher
degrees follow by shifting the unaugmented calculation.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti StackMHS.Betti
open StackMHS.Descent.CechBaseChange StackMHS.Weights.SimplicialTower
open scoped Simplicial StackMHS.Betti

namespace StackMHS.Boundary.ClosedFamily

section Augmentation

variable {S : Scheme.{0}} {Z X : SFT S} {ι : Type} [Finite ι] (D : ClosedFamily Z ι)
  (s : S.pt ℂ) (u : Z ⟶ X)

abbrev H0 (A : SFT S) := cohom ℚ (A.pt s) 0

/-- The augmentation is the space of functions on components of X. -/
def ambient : (D.branches s u).ordinary.X 0 ≃ₗ[ℚ] H0 s X :=
  (valueLinearEquiv (R := ℚ) (A := ℚ) (X := X.pt s)).symm

/-- Simultaneous restriction of a function to the vertices. -/
def vertex : H0 s Z →ₗ[ℚ] (D.branches s u).ordinary.X 1 :=
  (LinearMap.funLeft ℚ ℚ (componentMap s (D.levelBase 0))).comp
    (valueLinearEquiv (R := ℚ) (A := ℚ) (X := Z.pt s)).toLinearMap

theorem vertex_apply (a : H0 s Z) (x : (D.level 0).pt s) :
    (D.vertex s u a : ZerothHomotopy ((D.level 0).pt s) → ℚ) (.mk x) =
      value ((D.levelBase 0).an s x) a := rfl

theorem level_surjective (n : ℕ) : Function.Surjective ((D.levelBase n).an s) := by
  let t : D.arrow.left ⟶ D.level n :=
    lift D.arrow.hom (op ⦋n⦌) D.arrow.hom (fun _ => 𝟙 _) (fun _ => Category.id_comp _)
  have h : t ≫ D.levelBase n = D.arrow.hom := lift_base ..
  intro z
  have hs : Function.Surjective (D.arrow.hom.an s) :=
    Descent.SchemeDescent.an_surjective s D.arrow.hom
  obtain ⟨x, rfl⟩ := hs z
  exact ⟨t.an s x, by rw [← h, SFT.comp_an]; rfl⟩

theorem vertex_injective : Function.Injective (D.vertex s u) := by
  intro a b h
  apply value_ext
  intro z
  obtain ⟨x, rfl⟩ := D.level_surjective s 0 z
  rw [← D.vertex_apply s u a, ← D.vertex_apply s u b, h]

theorem d_zero (x : (D.branches s u).ordinary.X 0) :
    (D.branches s u).ordinary.d 0 1 x =
      D.vertex s u (pullH ℚ (u.an s) 0 (D.ambient s u x)) := by
  rw [Branches.ordinary_d]
  funext y
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective (X := (D.level 0).pt s) y
  change (D.branches s u).d 0 x (.mk y) = _
  rw [Branches.d_apply, Fin.sum_univ_one, D.vertex_apply, pullH_apply, value_pull]
  simp only [Branches.faceSign, Fin.val_zero, pow_zero, one_mul]
  change (x : ZerothHomotopy (X.pt s) → ℚ) (.mk (((D.levelBase 0) ≫ u).an s y)) = _
  rw [SFT.comp_an]
  exact (congrFun ((valueLinearEquiv (R := ℚ) (A := ℚ) (X := X.pt s)).apply_symm_apply x)
    (.mk (u.an s ((D.levelBase 0).an s y)))).symm

theorem d_vertex (a : H0 s Z) : (D.branches s u).ordinary.d 1 2 (D.vertex s u a) = 0 := by
  rw [Branches.ordinary_d]
  funext y
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective (X := (D.level 1).pt s) y
  change (D.branches s u).d 1 (D.vertex s u a) (.mk y) = (0 : ℚ)
  have he (i : Fin 2) :
      (D.vertex s u a : ZerothHomotopy ((D.level 0).pt s) → ℚ)
        ((D.branches s u).face i (.mk y)) = value ((D.levelBase 1).an s y) a := by
    change value ((D.reindex i.succAbove ≫ D.levelBase 0).an s y) a = _
    rw [D.reindex_base]
  rw [Branches.d_apply, Fin.sum_univ_two, he, he]
  simp [Branches.faceSign]

open StackMHS.Descent.SimplicialBetti

/-- Closed-cover descent in degree zero is the equalizer on the two
first levels, under the actual pullback map. -/
def vertexEquiv :
    H0 s Z ≃ₗ[ℚ] faceEqualizer (SFT.anFunctor s) ℚ D.arrow.cechNerve :=
  (D.cechEquiv s ℚ 0).trans (equalizerEquiv _ _ _)

open StackMHS.Descent.SimplicialCell hiding pullH in
theorem restrictZero_comparisonS {C : Type*} [Category C] (F : C ⥤ TopCat.{0})
    (R : Type) [Ring R] (Y : SimplicialObject.Augmented C) (a : cohom R (F.obj Y.right) 0) :
    restrictZero F R Y.left (comparisonS F R 0 Y a) =
      pullH R (F.map (Y.hom.app (op ⦋0⦌))).hom 0 a := by
  rw [restrictZero, LinearMap.comp_apply, comparisonS_apply]
  change Cell.singleS F R 0 _ (Cell.pullS F R 0 _ (Cell.pullS F R 0 (augmentation Y 1)
    ((Cell.singleS F R 0 Y.right).symm a))) = _
  erw [← Cell.pullS_comp_apply, Category.assoc, incl_augmentation, zeroIso_augmentation,
    Cell.singleS_pullS, LinearEquiv.apply_symm_apply]

theorem vertexEquiv_apply (a : H0 s Z) :
    (D.vertexEquiv s a).val = pullH ℚ ((D.levelBase 0).an s) 0 a :=
  restrictZero_comparisonS (SFT.anFunctor s) ℚ D.arrow.augmentedCechNerve a

/-- Evaluate a vertex cochain on the Čech vertices as a singular class. -/
def vertices : (D.branches s u).ordinary.X 1 ≃ₗ[ℚ] H0 s (D.level 0) :=
  (valueLinearEquiv (R := ℚ) (A := ℚ) (X := (D.level 0).pt s)).symm

@[simp] theorem vertices_apply (x : (D.branches s u).ordinary.X 1) (y : (D.level 0).pt s) :
    value y (D.vertices s u x) = (x : ZerothHomotopy ((D.level 0).pt s) → ℚ) (.mk y) :=
  congrFun ((valueLinearEquiv (R := ℚ) (A := ℚ) (X := (D.level 0).pt s)).apply_symm_apply x)
    (.mk y)

theorem vertices_vertex (a : H0 s Z) :
    D.vertices s u (D.vertex s u a) = (D.vertexEquiv s a).val := by
  rw [D.vertexEquiv_apply]
  apply value_ext
  intro y
  rw [D.vertices_apply, D.vertex_apply, pullH_apply, value_pull]

theorem vertex_cycles (x : (D.branches s u).ordinary.X 1) :
    (D.branches s u).ordinary.d 1 2 x = 0 ↔ x ∈ LinearMap.range (D.vertex s u) := by
  constructor
  · intro hx
    have h : D.vertices s u x ∈ faceEqualizer (SFT.anFunctor s) ℚ D.arrow.cechNerve := by
      apply (mem_faceEqualizer (SFT.anFunctor s) ℚ D.arrow.cechNerve _).mpr
      change pullH ℚ ((D.reindex (0 : Fin 2).succAbove).an s) 0 (D.vertices s u x) =
        pullH ℚ ((D.reindex (1 : Fin 2).succAbove).an s) 0 (D.vertices s u x)
      apply value_ext
      intro y
      rw [pullH_apply, pullH_apply, value_pull, value_pull, D.vertices_apply, D.vertices_apply]
      rw [Branches.ordinary_d] at hx
      have he := congrFun (show (D.branches s u).d 1 x = 0 from hx) (.mk y)
      rw [Branches.d_apply, Fin.sum_univ_two] at he
      simp only [Branches.faceSign, Fin.val_zero, Fin.val_one, pow_zero, one_mul, pow_one,
        neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply] at he
      exact sub_eq_zero.mp he
    obtain ⟨a, ha⟩ := (D.vertexEquiv s).surjective ⟨_, h⟩
    exact ⟨a, (D.vertices s u).injective ((D.vertices_vertex s u a).trans (congrArg Subtype.val ha))⟩
  · rintro ⟨a, rfl⟩
    exact D.d_vertex s u a

theorem ambient_cycles (x : (D.branches s u).ordinary.X 0) :
    (D.branches s u).ordinary.d 0 1 x = 0 ↔
      D.ambient s u x ∈ LinearMap.range (LinearMap.ker (pullH ℚ (u.an s) 0)).subtype := by
  rw [Submodule.range_subtype, LinearMap.mem_ker, D.d_zero,
    ← (D.vertex_injective s u).eq_iff (a := pullH ℚ (u.an s) 0 (D.ambient s u x)), map_zero]

/-- Augmentation degree zero identifies the kernel of restriction. -/
def augmentationKernel :
    (D.branches s u).ordinary.homology 0 ≃ₗ[ℚ] LinearMap.ker (pullH ℚ (u.an s) 0) :=
  Cochain.initial _ (D.ambient s u) _ (Submodule.subtype_injective _) (D.ambient_cycles s u)

/-- Vertices modulo the augmentation identify the cokernel of restriction. -/
def vertexQuotient :
    (D.branches s u).ordinary.homology 1 ≃ₗ[ℚ] H0 s Z ⧸ LinearMap.range (pullH ℚ (u.an s) 0) :=
  Cochain.quotient _ 0 (LinearEquiv.refl ℚ _) _ (D.vertex_injective s u)
    (D.vertex_cycles s u) (D.ambient s u) _ (D.d_zero s u)

/-- Degree-one class represented by the restrictions of a degree-zero class on Z. -/
def vertexClass : H0 s Z →ₗ[ℚ] (D.branches s u).ordinary.homology 1 :=
  Cochain.classOf _ 0 (LinearEquiv.refl ℚ _) _ (D.vertex_injective s u) (D.vertex_cycles s u)

theorem vertexClass_surjective : Function.Surjective (D.vertexClass s u) :=
  Cochain.classOf_surjective _ 0 _ _ _ _

theorem vertexClass_ker :
    LinearMap.ker (D.vertexClass s u) = LinearMap.range (pullH ℚ (u.an s) 0) :=
  Cochain.classOf_ker _ 0 (LinearEquiv.refl ℚ _) _ _ _ (D.ambient s u) _ (D.d_zero s u)

@[simp] theorem vertexQuotient_vertexClass (x : H0 s Z) :
    D.vertexQuotient s u (D.vertexClass s u x) =
      (LinearMap.range (pullH ℚ (u.an s) 0)).mkQ x :=
  Cochain.quotient_classOf _ 0 (LinearEquiv.refl ℚ _) _ _ _ (D.ambient s u) _ (D.d_zero s u) x

/-- Dual signed chains and ordinary cochains have the same cohomology. -/
def signedIso (n : ℕ) : (dualComplex (D.branches s u).chains).homology n ≅
    (D.branches s u).ordinary.homology n :=
  HomologicalComplex.homologyMapIso (D.branches s u).dualIso n ≪≫ (D.tuples s u).signedIso n

/-- The reduced cohomology class of a simultaneous restriction at vertices. -/
def reducedVertex :
    H0 s Z →ₗ[ℚ] reducedCohomology (D.branches s u).chains 0 (by decide) :=
  (D.signedIso s u 1).inv.hom.comp (D.vertexClass s u)

end Augmentation

section Weights

variable {K : Type} [Field K] [Geo.Mixed] {Z X : SchFT K} {ι : Type} [Finite ι]
  (D : ClosedFamily Z ι) (s : K →+* ℂ) (u : Z ⟶ X)

/-- Relative degree zero, including the case of an empty cover. -/
def relativeZero :
    (D.branches (Sp.pt s) u).ordinary.homology 0 ≃ₗ[ℚ] (relativeMHS s 0 u).W 0 :=
  (D.augmentationKernel (Sp.pt s) u).trans (SmoothPair.zeroEquiv s u).symm

variable [Smooth X.π] [IsQuasiProjective X.π]

/-- Relative degree one, without hypotheses on intersections or on Z. -/
def relativeOne :
    (D.branches (Sp.pt s) u).ordinary.homology 1 ≃ₗ[ℚ] (relativeMHS s 1 u).W 0 :=
  (D.vertexQuotient (Sp.pt s) u).trans (SmoothPair.oneEquiv s u)

@[simp] theorem relativeOne_vertexClass (x : H0 (Sp.pt s) Z) :
    (D.relativeOne s u (D.vertexClass (Sp.pt s) u x)).val =
      δH ℚ (u.an (Sp.pt s)) (show (0 : ℤ) + 1 = 1 by rfl) x := by
  rw [relativeOne, LinearEquiv.trans_apply, D.vertexQuotient_vertexClass,
    SmoothPair.oneEquiv_apply, SmoothPair.delta_apply]

variable [∀ k, IsQuasiProjective (D.piece k).π] (sm : D.SmoothIntersections)

/-- All augmented degrees identify with relative weight zero for a
smooth quasi-projective ambient and smooth intersections. -/
def ordinaryEquiv (n : ℕ) :
    (D.branches (Sp.pt s) u).ordinary.homology n ≃ₗ[ℚ] (relativeMHS s n u).W 0 := by
  match n with
  | 0 => exact D.relativeZero s u
  | 1 => exact D.relativeOne s u
  | n + 2 =>
    exact (D.shiftIso (Sp.pt s) u n).toLinearEquiv.trans
      (D.relativePositiveEquiv s sm u (n + 1) (by omega))

/-- The dual of the signed coinvariant complex computes relative weight zero. -/
def relativeEquiv (n : ℕ) :
    (dualComplex (D.branches (Sp.pt s) u).chains).homology n ≃ₗ[ℚ]
      (relativeMHS s n u).W 0 :=
  (D.signedIso (Sp.pt s) u n).toLinearEquiv.trans (D.ordinaryEquiv s u sm n)

/-- Reduced degree k corresponds to relative degree k + 1. -/
def reducedWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (D.branches (Sp.pt s) u).chains k hk ≃ₗ[ℚ]
      (relativeMHS s (k + 1) u).W 0 :=
  (D.relativeEquiv s u sm (augmentedDegree k hk)).trans
    (SmoothPair.reindex s u (augmentedDegree_cast k hk))

/-- The map in degree zero sends the restricted vertex function to
the genuine connecting class in relative singular cohomology. -/
@[simp] theorem reducedWeightZeroEquiv_vertex (x : H0 (Sp.pt s) Z) :
    (D.reducedWeightZeroEquiv s u sm 0 (by decide) (D.reducedVertex (Sp.pt s) u x)).val =
      δH ℚ (u.an (Sp.pt s)) (show (0 : ℤ) + 1 = 1 by rfl) x := by
  let e := D.signedIso (Sp.pt s) u 1
  change (D.relativeOne s u (e.hom (e.inv (D.vertexClass (Sp.pt s) u x)))).val = _
  rw [← ModuleCat.comp_apply, e.inv_hom_id]
  exact D.relativeOne_vertexClass s u x

end Weights

end StackMHS.Boundary.ClosedFamily
