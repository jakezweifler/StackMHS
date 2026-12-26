module

public import StackMHS.Betti.Cell.CohOps

/-!
# Octahedral exactness for cohomology of formal cells

For composable maps u : X ⟶ Y and v : Y ⟶ Z, the intervals of the
contravariant tower are the cones of v, uv, and u. We prove exactness of

    Hⁿ(cone v) ⟶ Hⁿ(cone uv) ⟶ Hⁿ(cone u) ⟶ Hⁿ⁺¹(cone v).

The last map uses the restriction to Y and the ordinary cone boundary
for v, with the sign convention of `Cell.coneδ`. This is a diagram chase
using the three long exact sequences from `Cell.coneLES`. The composite
of the first two arrows factors through the acyclic cone of the identity
of Y. No strictness of maps or choice of splittings is involved.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Cell

namespace StackMHS.Weights.CellTower

variable {C : Type*} [Category* C] {X Y Z : Cell C} (u : X ⟶ Y) (v : Y ⟶ Z)
  (uv : X ⟶ Z) (e : u ≫ v = uv)

/-- The first map of cones, before contravariant cohomology. -/
abbrev leftArrow : cone uv ⟶ cone v :=
  coneMap uv v u (𝟙 Z) (by rw [e, Category.comp_id])

/-- The second map of cones, before contravariant cohomology. -/
abbrev rightArrow : cone u ⟶ cone uv :=
  coneMap u uv (𝟙 X) v (by rw [e, Category.id_comp])

theorem factorization :
    rightArrow u v uv e ≫ leftArrow u v uv e =
      coneMap u (𝟙 Y) u (𝟙 Y) rfl ≫ coneMap (𝟙 Y) v (𝟙 Y) v rfl := by
  unfold rightArrow leftArrow
  simp only [coneMap_comp, Category.id_comp, Category.comp_id]

variable (P : Cᵒᵖ ⥤ Cx) {i j : ℤ}

/-- The connecting homomorphism for three nested intervals. -/
def connecting (h : i + 1 = j) :
    ((cone u).coh P).H i →+ ((cone v).coh P).H j :=
  (coneδ P v h).comp ((pull P (inCone u)).H i)

theorem cone_id_acyclic (Y : Cell C) (i : ℤ) : Subsingleton (((cone (𝟙 Y)).coh P).H i) := by
  apply (coneLES P (𝟙 Y)).bijective_g_iff.mp _ i
  intro j
  rw [pull_id, Cx.id_H]
  exact Function.bijective_id

theorem composite_zero (x : ((cone v).coh P).H i) :
    (pull P (rightArrow u v uv e)).H i ((pull P (leftArrow u v uv e)).H i x) = 0 := by
  rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← pull_comp, factorization,
    pull_comp, Cx.comp_H, AddMonoidHom.comp_apply]
  rw [(cone_id_acyclic P Y i).elim ((pull P (coneMap (𝟙 Y) v (𝟙 Y) v rfl)).H i x) 0,
    map_zero]

theorem restrict_left (x : ((cone v).coh P).H i) :
    (pull P (inCone uv)).H i ((pull P (leftArrow u v uv e)).H i x) =
      (pull P (inCone v)).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← pull_comp]
  simp only [leftArrow, inCone_coneMap, Category.id_comp]

theorem restrict_right (x : ((cone uv).coh P).H i) :
    (pull P (inCone u)).H i ((pull P (rightArrow u v uv e)).H i x) =
      (pull P v).H i ((pull P (inCone uv)).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, ← pull_comp]
  simp only [rightArrow, inCone_coneMap, pull_comp, Cx.comp_H, AddMonoidHom.comp_apply]

theorem left_δ (h : i + 1 = j) (x : (Y.coh P).H i) :
    (pull P (leftArrow u v uv e)).H j (coneδ P v h x) = coneδ P uv h ((pull P u).H i x) :=
  DFunLike.congr_fun ((coneLES_naturality P uv v u (𝟙 Z)
    (by rw [e, Category.comp_id])).comm_δ h).symm x

theorem right_δ (h : i + 1 = j) (x : (X.coh P).H i) :
    (pull P (rightArrow u v uv e)).H j (coneδ P uv h x) = coneδ P u h x := by
  have hδ := DFunLike.congr_fun ((coneLES_naturality P u uv (𝟙 X) v
    (by rw [e, Category.id_comp])).comm_δ h).symm x
  simpa only [pull_id, Cx.id_H, AddMonoidHom.comp_apply, AddMonoidHom.id_apply] using hδ

include e in
theorem pull_uv (x : (Z.coh P).H i) :
    (pull P uv).H i x = (pull P u).H i ((pull P v).H i x) := by
  rw [← e, pull_comp, Cx.comp_H, AddMonoidHom.comp_apply]

/-- The octahedral long exact sequence in cohomology of formal cells.
This applies to any cochain theory on the underlying category. -/
theorem octahedral :
    Cx.LES (pull P (leftArrow u v uv e)).H (pull P (rightArrow u v uv e)).H
      (fun {_ _} h => connecting u v P h) where
  left {i j} h x := by
    constructor
    · intro hx
      have hj : (pull P (inCone v)).H j x = 0 := by
        rw [← restrict_left u v uv e P, hx, map_zero]
      obtain ⟨y, rfl⟩ := ((coneLES P v).left h x).mp hj
      rw [left_δ] at hx
      obtain ⟨z, hz⟩ := ((coneLES P uv).right h _).mp hx
      rw [pull_uv u v uv e P] at hz
      obtain ⟨w, hw⟩ := ((coneLES P u).mid i (y - (pull P v).H i z)).mp
        (by rw [map_sub, hz, sub_self])
      exact ⟨w, by rw [connecting, AddMonoidHom.comp_apply, hw, map_sub,
        ((coneLES P v).right h).apply_apply_eq_zero, sub_zero]⟩
    · rintro ⟨w, rfl⟩
      rw [connecting, AddMonoidHom.comp_apply, left_δ,
        ((coneLES P u).mid i).apply_apply_eq_zero, map_zero]
  mid j x := by
    constructor
    · intro hx
      have hj : (pull P v).H j ((pull P (inCone uv)).H j x) = 0 := by
        rw [← restrict_right u v uv e P, hx, map_zero]
      obtain ⟨y, hy⟩ := ((coneLES P v).mid j _).mp hj
      have h := sub_add_cancel j 1
      obtain ⟨z, hz⟩ := ((coneLES P uv).left h (x - (pull P (leftArrow u v uv e)).H j y)).mp
        (by rw [map_sub, restrict_left, hy, sub_self])
      have hz' : coneδ P u h z = 0 := by
        rw [← right_δ u v uv e P, hz, map_sub, hx, composite_zero, sub_zero]
      obtain ⟨w, hw⟩ := ((coneLES P u).right h z).mp hz'
      exact ⟨coneδ P v h w + y, by rw [map_add, left_δ, hw, hz, sub_add_cancel]⟩
    · rintro ⟨y, rfl⟩
      exact composite_zero u v uv e P y
  right {i j} h x := by
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := ((coneLES P v).right h _).mp hx
      obtain ⟨y, hy⟩ := ((coneLES P uv).mid i z).mp
        (by rw [pull_uv u v uv e P, hz, ((coneLES P u).mid i).apply_apply_eq_zero])
      have h' := sub_add_cancel i 1
      obtain ⟨w, hw⟩ := ((coneLES P u).left h' (x - (pull P (rightArrow u v uv e)).H i y)).mp
        (by rw [map_sub, restrict_right, hy, hz, sub_self])
      exact ⟨coneδ P uv h' w + y, by rw [map_add, right_δ, hw, sub_add_cancel]⟩
    · rintro ⟨y, rfl⟩
      rw [connecting, AddMonoidHom.comp_apply, restrict_right,
        ((coneLES P v).right h).apply_apply_eq_zero]

end StackMHS.Weights.CellTower
