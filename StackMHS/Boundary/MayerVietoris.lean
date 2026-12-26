module

public import StackMHS.Hodge.Relative
public import StackMHS.Hodge.Biproduct
public import StackMHS.Boundary.ClosedCover

/-!
# Mayer–Vietoris for a binary closed cover

Given two closed subschemes covering Z and a closed overlap supported on
their intersection, proper excision identifies the cohomology of the pairs
(Z, left) and (right, overlap). Chasing their exact sequences gives the
Mayer–Vietoris maps and exactness in mixed Hodge structures. The difference
map is right restriction minus left restriction, as for an edge oriented
from left to right. The connecting morphism uses the actual singular
mapping-fiber boundary. Nilpotents on the overlap play no role.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary

namespace BinaryClosedCover

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] {Z : SchFT K} (C : BinaryClosedCover Z)

variable [Geo.Mixed] (s : K →+* ℂ) (i : ℤ) {j : ℤ}

/-- Proper excision on the actual relative singular groups, preserving W and F. -/
def excision :
    MHSCat.of (relativeMHS s i C.leftIn) ≅ MHSCat.of (relativeMHS s i C.toRight) :=
  relativeProperIso s i C.toRight C.leftIn C.rightIn C.toLeft C.properExcision C.preimage C.comm

/-- Direct sum of the cohomology of the two pieces. -/
abbrev pieces := (singularMHS s i C.left).prod (singularMHS s i C.right)

/-- Restrict simultaneously to the two pieces. -/
def restrict : MHS.Hom (singularMHS s i Z) (C.pieces s i) :=
  ((singularMHS s i C.left).inl (singularMHS s i C.right)).comp (singularPull s i C.leftIn) +
  ((singularMHS s i C.left).inr (singularMHS s i C.right)).comp (singularPull s i C.rightIn)

@[simp] theorem restrict_apply (x : cohom ℚ (Z.pt (Sp.pt s)) i) :
    C.restrict s i x = (singularPull s i C.leftIn x, singularPull s i C.rightIn x) := by
  change (_, (0 : cohom ℚ (C.right.pt (Sp.pt s)) i)) +
    ((0 : cohom ℚ (C.left.pt (Sp.pt s)) i), _) = _
  simp

/-- Restriction to the overlap, with the orientation left to right. -/
def difference : MHS.Hom (C.pieces s i) (singularMHS s i C.overlap) :=
  (singularPull s i C.toRight).comp ((singularMHS s i C.left).snd (singularMHS s i C.right)) -
  (singularPull s i C.toLeft).comp ((singularMHS s i C.left).fst (singularMHS s i C.right))

@[simp] theorem difference_apply (x : cohom ℚ (C.left.pt (Sp.pt s)) i ×
    cohom ℚ (C.right.pt (Sp.pt s)) i) :
    C.difference s i x = singularPull s i C.toRight x.2 - singularPull s i C.toLeft x.1 := by
  rw [difference, sub_eq_add_neg, sub_eq_add_neg]
  rfl

/-- The connecting morphism for the closed cover. -/
def connecting (h : i + 1 = j) : MHS.Hom (singularMHS s i C.overlap) (singularMHS s j Z) :=
  (relativeProjection s j C.leftIn).comp
    ((MHSCat.hom (C.excision s j).inv).comp (relativeDelta s i C.toRight h))

theorem pull_comm (x : cohom ℚ (Z.pt (Sp.pt s)) i) :
    singularPull s i C.toLeft (singularPull s i C.leftIn x) =
      singularPull s i C.toRight (singularPull s i C.rightIn x) := by
  simp only [singularPull_toLinearMap, ← pullH_comp_apply, ← SFT.comp_an, C.comm]

theorem projection_comm (x : relCohom ℚ (C.leftIn.an (Sp.pt s)) i) :
    relativeProjection s i C.toRight (MHSCat.hom (C.excision s i).hom x) =
      singularPull s i C.rightIn (relativeProjection s i C.leftIn x) :=
  DFunLike.congr_fun (relativeProjection_natural s i C.toRight C.leftIn
    C.rightIn C.toLeft C.comm) x

theorem delta_comm (h : i + 1 = j) (x : cohom ℚ (C.left.pt (Sp.pt s)) i) :
    MHSCat.hom (C.excision s j).hom (relativeDelta s i C.leftIn h x) =
      relativeDelta s i C.toRight h (singularPull s i C.toLeft x) :=
  DFunLike.congr_fun (relativeDelta_natural s i C.toRight C.leftIn
    C.rightIn C.toLeft C.comm h) x

@[simp] theorem excision_inv_hom (x : relCohom ℚ (C.toRight.an (Sp.pt s)) i) :
    MHSCat.hom (C.excision s i).hom (MHSCat.hom (C.excision s i).inv x) = x :=
  congrArg (fun f => MHSCat.hom f x) (C.excision s i).inv_hom_id

@[simp] theorem excision_hom_inv (x : relCohom ℚ (C.leftIn.an (Sp.pt s)) i) :
    MHSCat.hom (C.excision s i).inv (MHSCat.hom (C.excision s i).hom x) = x :=
  congrArg (fun f => MHSCat.hom f x) (C.excision s i).hom_inv_id

@[simp] theorem projection_inv (x : relCohom ℚ (C.toRight.an (Sp.pt s)) i) :
    singularPull s i C.rightIn (relativeProjection s i C.leftIn
      (MHSCat.hom (C.excision s i).inv x)) = relativeProjection s i C.toRight x := by
  rw [← projection_comm, excision_inv_hom]

@[simp] theorem inv_delta (h : i + 1 = j) (a : cohom ℚ (C.left.pt (Sp.pt s)) i) :
    MHSCat.hom (C.excision s j).inv
      (relativeDelta s i C.toRight h (singularPull s i C.toLeft a)) =
        relativeDelta s i C.leftIn h a := by
  rw [← delta_comm, excision_hom_inv]

theorem connecting_apply (h : i + 1 = j) (a : cohom ℚ (C.overlap.pt (Sp.pt s)) i) :
    C.connecting s i h a = relativeProjection s j C.leftIn
      (MHSCat.hom (C.excision s j).inv (relativeDelta s i C.toRight h a)) := rfl

/-- Two classes agreeing on the overlap glue. First lift the left class,
then correct the right class using relative cohomology and excision. -/
theorem exact_restrict_difference :
    Function.Exact (C.restrict s i).toLinearMap (C.difference s i).toLinearMap := by
  rintro ⟨a, b⟩
  rw [difference_apply, sub_eq_zero]
  change singularPull s i C.toRight b = singularPull s i C.toLeft a ↔ _
  constructor
  · intro h
    have h₁ : relativeDelta s i C.leftIn rfl a = 0 := by
      rw [← C.inv_delta s i rfl, ← h, (relative_exact s i C.toRight rfl).2.1.apply_apply_eq_zero,
        map_zero]
    obtain ⟨x, hx⟩ := ((relative_exact s i C.leftIn rfl).2.1 a).mp h₁
    have h₂ : singularPull s i C.toRight (b - singularPull s i C.rightIn x) = 0 := by
      rw [map_sub, ← pull_comm, hx, h, sub_self]
    obtain ⟨y, hy⟩ := ((relative_exact s i C.toRight rfl).1 _).mp h₂
    refine ⟨x + relativeProjection s i C.leftIn (MHSCat.hom (C.excision s i).inv y), ?_⟩
    rw [restrict_apply, map_add, map_add, hx, projection_inv, hy,
      (relative_exact s i C.leftIn rfl).1.apply_apply_eq_zero, add_zero, add_sub_cancel]
  · rintro ⟨x, hx⟩
    rw [restrict_apply] at hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact (C.pull_comm s i x).symm

/-- A class on the overlap is a difference exactly when its connecting
class is zero. -/
theorem exact_difference_connecting (h : i + 1 = j) :
    Function.Exact (C.difference s i).toLinearMap (C.connecting s i h).toLinearMap := by
  intro z
  rw [connecting_apply]
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := ((relative_exact s i C.leftIn h).2.2 _).mp hz
    have h₁ : relativeDelta s i C.toRight h (z - singularPull s i C.toLeft a) = 0 := by
      rw [map_sub, ← delta_comm, ha, excision_inv_hom, sub_self]
    obtain ⟨b, hb⟩ := ((relative_exact s i C.toRight h).2.1 _).mp h₁
    refine ⟨(-a, b), ?_⟩
    rw [difference_apply]
    change singularPull s i C.toRight b - singularPull s i C.toLeft (-a) = z
    rw [hb, map_neg, sub_neg_eq_add, sub_add_cancel]
  · rintro ⟨⟨a, b⟩, rfl⟩
    rw [difference_apply, map_sub, map_sub, map_sub, inv_delta,
      (relative_exact s i C.toRight h).2.1.apply_apply_eq_zero, map_zero, map_zero,
      (relative_exact s i C.leftIn h).2.2.apply_apply_eq_zero, sub_zero]

/-- A class on the union vanishing on both closed subschemes comes from
the overlap in the preceding degree. -/
theorem exact_connecting_restrict (h : i + 1 = j) :
    Function.Exact (C.connecting s i h).toLinearMap (C.restrict s j).toLinearMap := by
  intro x
  rw [restrict_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨y, rfl⟩ := ((relative_exact s j C.leftIn rfl).1 _).mp h₁
    rw [← projection_comm] at h₂
    obtain ⟨z, hz⟩ := ((relative_exact s i C.toRight h).2.2 _).mp h₂
    exact ⟨z, by rw [connecting_apply, hz, excision_hom_inv]⟩
  · rintro ⟨z, rfl⟩
    rw [connecting_apply, projection_inv]
    exact ⟨(relative_exact s j C.leftIn rfl).1.apply_apply_eq_zero _,
      (relative_exact s i C.toRight h).2.2.apply_apply_eq_zero _⟩

/-- Mayer–Vietoris remains exact at each weight step without an additional
strictness assumption. -/
theorem weight_exact (h : i + 1 = j) (w : ℤ) :
    Function.Exact ((C.restrict s i).weightMap w) ((C.difference s i).weightMap w) ∧
    Function.Exact ((C.difference s i).weightMap w) ((C.connecting s i h).weightMap w) ∧
    Function.Exact ((C.connecting s i h).weightMap w) ((C.restrict s j).weightMap w) :=
  ⟨MHS.Hom.weight_exact _ _ (C.exact_restrict_difference s i) w,
    MHS.Hom.weight_exact _ _ (C.exact_difference_connecting s i h) w,
    MHS.Hom.weight_exact _ _ (C.exact_connecting_restrict s i h) w⟩

/-- The same long exact sequence on weight-graded pieces. -/
theorem graded_exact (h : i + 1 = j) (w : ℤ) :
    Function.Exact ((C.restrict s i).grWeightMap w) ((C.difference s i).grWeightMap w) ∧
    Function.Exact ((C.difference s i).grWeightMap w) ((C.connecting s i h).grWeightMap w) ∧
    Function.Exact ((C.connecting s i h).grWeightMap w) ((C.restrict s j).grWeightMap w) :=
  ⟨MHS.Hom.grWeight_exact _ _ (C.exact_restrict_difference s i) w,
    MHS.Hom.grWeight_exact _ _ (C.exact_difference_connecting s i h) w,
    MHS.Hom.grWeight_exact _ _ (C.exact_connecting_restrict s i h) w⟩

end BinaryClosedCover

end StackMHS.Boundary
