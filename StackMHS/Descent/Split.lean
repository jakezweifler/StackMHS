module

public import StackMHS.Descent.Homotopy
public import StackMHS.Descent.SimplicialBetti
public import Mathlib.AlgebraicTopology.ExtraDegeneracy

/-!
# Descent for split augmented simplicial objects

We use the standard extra degeneracy contraction, see mathlib's
`SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv`. For the finite
formal complexes the contraction is from level n to level n+1. On cochains
the restriction of the larger truncation factors up to homotopy through
the augmentation. Thus the augmentation induces an isomorphism in each
stabilized degree, for every uniformly bounded-below cochain presheaf.

This applies in particular to singular cochains on the Čech nerve of a
split epimorphism. The evaluation functor into spaces need not preserve
limits. A local section alone is insufficient for this global contraction.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open scoped Simplicial

universe u v w
namespace StackMHS.Descent

variable {C : Type u} [Category.{v} C]

namespace SimplicialCell

open ZArrow

variable (X : SimplicialObject.Augmented C) (n : ℕ)

/-- Formal integral arrow of the augmentation in degree zero. -/
def epsilon : X.left _⦋0⦌ ⟶ℤ X.right := FreeAddCommGroup.of (X.hom.app (op ⦋0⦌))

theorem boundary_epsilon (j : ℕ) : comp (boundary X.left j 0) (epsilon X) = 0 := by
  by_cases hj : j = 1
  · subst j
    have he (i : Fin 2) : X.left.δ i ≫ X.hom.app (op ⦋0⦌) = X.hom.app (op ⦋1⦌) := by
      exact (X.hom.naturality (SimplexCategory.δ i).op).trans (Category.comp_id _)
    rw [boundary_one, epsilon, sub_comp, of_comp_of, of_comp_of, he, he, sub_self]
  · rw [boundary_zero _ _ _ hj, zero_comp]

/-- The augmentation from the finite simplicial chains to the target object. -/
def augmentation : obj n X.left ⟶ Cell.single X.right where
  f i _ := comp (delta (obj n X.left).X i (0 : Fin (n+1))) (epsilon X)
  f_deg i _ h := by
    erw [delta_of_ne _ (show i ≠ (0 : Fin (n+1)) from fun e => h (e ▸ rfl)), zero_comp]
  comm i k := by
    simp only [Cell.single_d, comp_zero, Finset.sum_const_zero]
    erw [Fintype.sum_eq_single (0 : Fin (n+1)) (fun j hj => by
      erw [delta_of_ne _ hj, zero_comp, comp_zero]), delta_self, id_comp]
    exact (boundary_epsilon X i.val).symm

theorem augmentation_zero :
    (augmentation X n).f (0 : Fin (n+1)) () = epsilon X := by
  unfold augmentation
  simp only [delta_self]
  exact id_comp _

theorem augmentation_succ (i : Fin n) :
    (augmentation X n).f i.succ () = 0 :=
  (augmentation X n).f_deg _ _ (by simp; omega)

theorem incl_augmentation {n m : ℕ} (h : n ≤ m) :
    incl X.left h ≫ augmentation X m = augmentation X n := by
  apply Cell.Hom.ext
  intro i j
  cases j
  change Fin (n+1) at i
  rw [(incl_spot X.left h i).toRow.comp_entry]
  cases i using Fin.cases with
  | zero =>
    change comp _ ((augmentation X m).f (0 : Fin (m+1)) ()) = _
    rw [augmentation_zero, augmentation_zero]
    exact id_comp _
  | succ i =>
    rw [(augmentation X m).f_deg _ _ (by simp; omega), comp_zero, augmentation_succ]

theorem zeroIso_augmentation :
    (zeroIso X.left).hom ≫ augmentation X 0 = Cell.singleMap (X.hom.app (op ⦋0⦌)) := by
  apply Cell.Hom.ext
  intro i j
  cases i
  cases j
  rw [(zeroIso_hom_row X.left).comp_entry, augmentation_zero]
  exact id_comp _

theorem comp_single_entry {A D : Cell C} {B : C} (f : A ⟶ Cell.single B)
    (g : Cell.single B ⟶ D) (i j) :
    (f ≫ g).f i j = comp (f.f i ()) (g.f () j) := by
  rw [Cell.comp_f]
  exact Fintype.sum_eq_single () (fun k hk => (hk (Subsingleton.elim (show Unit from k) ())).elim)

theorem augmentation_natural {X Y : SimplicialObject.Augmented C} (f : X ⟶ Y) :
    map n f.left ≫ augmentation Y n = augmentation X n ≫ Cell.singleMap f.right := by
  apply Cell.Hom.ext
  intro i j
  cases j
  change Fin (n+1) at i
  rw [(map_row n f.left i).comp_entry, comp_single_entry]
  cases i using Fin.cases with
  | zero =>
    change comp _ ((augmentation Y n).f (0 : Fin (n+1)) ()) =
      comp ((augmentation X n).f (0 : Fin (n+1)) ()) (FreeAddCommGroup.of f.right)
    rw [augmentation_zero, augmentation_zero]
    unfold epsilon
    erw [of_comp_of, of_comp_of]
    exact congrArg FreeAddCommGroup.of (SimplicialObject.Augmented.w₀ f)
  | succ i =>
    change comp _ ((augmentation Y n).f i.succ ()) =
      comp ((augmentation X n).f i.succ ()) _
    rw [augmentation_succ, augmentation_succ, comp_zero, zero_comp]

variable (ed : SimplicialObject.Augmented.ExtraDegeneracy X)

/-- The section of the augmentation enters the degree-zero term. -/
def sectionMap : Cell.single X.right ⟶ obj n X.left :=
  Cell.singleMap ed.s' ≫ (zeroIso X.left).hom ≫ incl X.left (Nat.zero_le n)

theorem sectionMap_zero :
    (sectionMap X n ed).f () (0 : Fin (n+1)) = FreeAddCommGroup.of ed.s' := by
  have he := ((zeroIso_hom_row X.left).comp
    (incl_spot X.left (Nat.zero_le n) (0 : Fin 1)).toRow).eq
  rw [sectionMap, comp_single_entry]
  erw [he, Cell.singleMap_f, id_comp, comp_id]

theorem sectionMap_augmentation :
    sectionMap X n ed ≫ augmentation X n = 𝟙 _ := by
  rw [sectionMap, Category.assoc, Category.assoc, incl_augmentation, zeroIso_augmentation,
    ← Cell.singleMap_comp, ed.s'_comp_ε, Cell.singleMap_id]

theorem sectionMap_incl {n m : ℕ} (h : n ≤ m) :
    sectionMap X n ed ≫ incl X.left h = sectionMap X m ed := by
  rw [sectionMap, sectionMap, Category.assoc, Category.assoc, incl_trans]

/-- In horizontal degree zero, the contraction leaves the projector
factoring through the augmentation. -/
theorem contract_zero :
    comp (FreeAddCommGroup.of (ed.s 0)) (boundary X.left 1 0) =
      FreeAddCommGroup.of (𝟙 _) - comp (epsilon X) (FreeAddCommGroup.of ed.s') := by
  rw [boundary_one, comp_sub, of_comp_of, of_comp_of, ed.s_comp_δ₀, ed.s₀_comp_δ₁,
    epsilon, of_comp_of]

/-- Positive degrees contract completely by cancellation of consecutive
faces after insertion of the extra degeneracy. -/
theorem contract_succ (j : ℕ) :
    comp (FreeAddCommGroup.of (ed.s (j+1))) (boundary X.left (j+2) (j+1)) +
      comp (boundary X.left (j+1) j) (FreeAddCommGroup.of (ed.s j)) =
        FreeAddCommGroup.of (𝟙 _) := by
  rw [boundary_succ, boundary_succ, Fin.sum_univ_succ (n := j+2), comp_add, comp_sum,
    sum_comp]
  simp only [comp_neg, comp_zsmul, zsmul_comp, of_comp_of, ed.s_comp_δ₀, ed.s_comp_δ,
    Fin.val_zero, Fin.val_succ, pow_zero, one_smul, pow_succ, mul_neg_one,
    neg_smul, Finset.sum_neg_distrib, neg_add_cancel_right]

/-- Homotopy from the inclusion of truncations to the composite of
augmentation and section. The upper differential uses level n+1. -/
def contraction :
    CellHomotopy (incl X.left (Nat.le_succ n))
      (augmentation X n ≫ sectionMap X (n+1) ed) := by
  refine ofSteps _ _ (fun j => FreeAddCommGroup.of (ed.s j)) ?_ ?_
  · erw [(incl_spot X.left (Nat.le_succ n) (0 : Fin (n+1))).toRow.eq, comp_single_entry,
      augmentation_zero, sectionMap_zero]
    exact contract_zero X ed
  · intro i
    erw [(incl_spot X.left (Nat.le_succ n) i.succ).toRow.eq, comp_single_entry,
      augmentation_succ, zero_comp, sub_zero]
    exact contract_succ X ed i.val

variable (P : Cᵒᵖ ⥤ Cx.{w}) {a b : ℤ}

theorem section_leftInverse :
    Function.LeftInverse ((Cell.pull P (sectionMap X n ed)).H a)
      ((Cell.pull P (augmentation X n)).H a) := by
  intro x
  have h := congrArg (fun f => (Cell.pull P f).H a x) (sectionMap_augmentation X n ed)
  rw [Cell.pull_comp, Cx.comp_H, Cell.pull_id, Cx.id_H] at h
  exact h

theorem section_rightInverse
    (hX : ∀ j : ℕ, (P.obj (op (X.left _⦋j⦌))).IsGE b) (ha : a < (n : ℤ) + b) :
    Function.RightInverse ((Cell.pull P (sectionMap X n ed)).H a)
      ((Cell.pull P (augmentation X n)).H a) := by
  intro x
  obtain ⟨y, rfl⟩ := (bijective_pull_H P X.left hX (Nat.le_succ n) ha).surjective x
  have h := ((contraction X n ed).pull P).H_eq a
  rw [← sectionMap_incl X ed (Nat.le_succ n), Cell.pull_comp, Cell.pull_comp,
    Cx.comp_H, Cx.comp_H] at h
  exact DFunLike.congr_fun h.symm y

include ed in
theorem bijective_pull_augmentation
    (hX : ∀ j : ℕ, (P.obj (op (X.left _⦋j⦌))).IsGE b) (ha : a < (n : ℤ) + b) :
    Function.Bijective ((Cell.pull P (augmentation X n)).H a) :=
  ⟨(section_leftInverse X n ed P).injective,
    (section_rightInverse X n ed P hX ha).surjective⟩

end SimplicialCell

namespace SimplicialBetti

open SimplicialCell hiding pullH
open OAI.NumberTheory.Transcendence.Betti

variable (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)

theorem pullS_homotopy {X Y : SimplicialObject C} {f g : X ⟶ Y}
    (H : SimplicialObject.Homotopy f g) :
    pullS F R a f = pullS F R a g := by
  ext x
  exact DFunLike.congr_fun
    (stablePull_homotopy (via F R) a (via_nonnegative F R Y) H) x

variable (X : SimplicialObject.Augmented C)

/-- Pullback along the augmentation, for any augmented simplicial diagram. -/
def comparisonS : cohom R (F.obj X.right) a →ₗ[R] HS F R X.left a :=
  (Cell.pullS F R a (augmentation X (stableLevel 0 a))).comp
    (Cell.singleS F R a X.right).symm.toLinearMap

theorem comparisonS_apply (x : cohom R (F.obj X.right) a) :
    comparisonS F R a X x = Cell.pullS F R a (augmentation X (stableLevel 0 a))
      ((Cell.singleS F R a X.right).symm x) := rfl

theorem comparisonS_natural {X Y : SimplicialObject.Augmented C}
    (f : X ⟶ Y) (x : cohom R (F.obj Y.right) a) :
    pullS F R a f.left (comparisonS F R a Y x) =
      comparisonS F R a X (pullH R (F.map f.right).hom a x) := by
  rw [comparisonS_apply, comparisonS_apply, pullS, ← Cell.pullS_comp_apply,
    augmentation_natural, Cell.pullS_comp_apply]
  congr 1
  apply (Cell.singleS F R a X.right).injective
  rw [Cell.singleS_pullS, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem compareS_comparisonS {n : ℕ} (ha : a < (n : ℤ)) (x : cohom R (F.obj X.right) a) :
    compareS F R X.left ha
      (Cell.pullS F R a (augmentation X n) ((Cell.singleS F R a X.right).symm x)) =
        comparisonS F R a X x := by
  rw [compareS_apply, ← Cell.pullS_comp_apply, incl_augmentation]
  rfl

/-- Descent for singular cohomology in every integer degree, with an
explicit inverse induced by the section at the vertices. -/
def splitEquivS (ed : SimplicialObject.Augmented.ExtraDegeneracy X) :
    cohom R (F.obj X.right) a ≃ₗ[R] HS F R X.left a :=
  let n := stableLevel 0 a
  let e : (Cell.single X.right).HS F R a ≃ₗ[R] HS F R X.left a :=
    { Cell.pullS F R a (augmentation X n) with
      invFun := Cell.pullS F R a (sectionMap X n ed)
      left_inv := section_leftInverse X n ed (via F R)
      right_inv := section_rightInverse X n ed (via F R)
        (via_nonnegative F R X.left) (stableLevel_le.mp le_rfl) }
  (Cell.singleS F R a X.right).symm.trans e

@[simp] theorem splitEquivS_apply (ed : SimplicialObject.Augmented.ExtraDegeneracy X)
    (x : cohom R (F.obj X.right) a) :
    splitEquivS F R a X ed x = comparisonS F R a X x := rfl

theorem splitEquivS_symm_apply (ed : SimplicialObject.Augmented.ExtraDegeneracy X)
    (x : HS F R X.left a) :
    (splitEquivS F R a X ed).symm x =
      Cell.singleS F R a X.right
        (Cell.pullS F R a (sectionMap X (stableLevel 0 a) ed) x) := rfl

/-- Čech descent for any split cover for which the finite fiber powers
exist. The map from the base is independent of the chosen splitting. -/
def splitCechEquivS (p : Arrow C)
    [∀ n : ℕ, Limits.HasWidePullback p.right (fun _ : Fin (n+1) => p.left) (fun _ => p.hom)]
    (s : SplitEpi p.hom) :
    cohom R (F.obj p.right) a ≃ₗ[R] HS F R p.cechNerve a :=
  splitEquivS F R a p.augmentedCechNerve
    (Arrow.AugmentedCechNerve.extraDegeneracy p s)

theorem splitCechEquivS_natural {p q : Arrow C}
    [∀ n : ℕ, Limits.HasWidePullback p.right (fun _ : Fin (n+1) => p.left) (fun _ => p.hom)]
    [∀ n : ℕ, Limits.HasWidePullback q.right (fun _ : Fin (n+1) => q.left) (fun _ => q.hom)]
    (f : p ⟶ q) (s : SplitEpi p.hom) (t : SplitEpi q.hom) (x : cohom R (F.obj q.right) a) :
    pullS F R a (Arrow.mapCechNerve f)
      (splitCechEquivS F R a q t x) =
      splitCechEquivS F R a p s (pullH R (F.map f.right).hom a x) :=
  comparisonS_natural F R a (Arrow.mapAugmentedCechNerve f) x

end SimplicialBetti

end StackMHS.Descent
