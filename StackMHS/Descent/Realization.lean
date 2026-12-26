module

public import StackMHS.Descent.LocalSections
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite

/-!
# Realizing Čech diagrams

A finite-limit-preserving functor into spaces carries the augmented Čech
nerve to the Čech nerve of the realized arrow. The comparison is proved
at each level by preservation of the relevant finite wide pullback. We
transport the row criterion along this identification and obtain descent
for any augmented diagram isomorphic to a Čech nerve.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped Simplicial

universe u v w

namespace StackMHS.Descent.Realization

open SimplicialCell SimplicialBetti

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{0})

/-- Apply F levelwise, including the augmentation target. -/
abbrev realize := (SimplicialObject.Augmented.whiskering C TopCat).obj F

section Powers

variable [HasFiniteLimits C] [PreservesFiniteLimits F] (p : Arrow C)

/-- Shape diagram defining the (n+1)-fold fiber power. -/
abbrev power {D : Type*} [Category* D] (u : Arrow D) (n : ℕ) :=
  WidePullbackShape.wideCospan u.right (fun _ : Fin (n+1) => u.left) (fun _ => u.hom)

/-- Realization commutes with the finite wide cospan itself. -/
def mapPower (n : ℕ) :
    power p n ⋙ F ≅ power (Arrow.mk (F.map p.hom)) n :=
  WidePullbackShape.functorExt (Iso.refl _) (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The levelwise comparison of Čech nerves. -/
def level (n : ℕ) :
    F.obj (p.cechNerve _⦋n⦌) ≅ (Arrow.mk (F.map p.hom)).cechNerve _⦋n⦌ :=
  preservesLimitIso F (power p n) ≪≫ HasLimit.isoOfNatIso (mapPower F p n)

theorem level_proj (n : ℕ) (i : Fin (n+1)) :
    (level F p n).hom ≫ CechZero.proj (F.map p.hom) n i =
      F.map (WidePullback.π (objs := fun _ : Fin (n+1) => p.left) (fun _ => p.hom) i) := by
  change (level F p n).hom ≫ limit.π (power (Arrow.mk (F.map p.hom)) n) (some i) =
    F.map (limit.π (power p n) (some i))
  rw [level, Iso.trans_hom, Category.assoc, HasLimit.isoOfNatIso_hom_π,
    preservesLimitIso_hom_π_assoc]
  exact Category.comp_id _

theorem level_base (n : ℕ) :
    (level F p n).hom ≫ CechZero.base (F.map p.hom) n =
      F.map (WidePullback.base (objs := fun _ : Fin (n+1) => p.left) (fun _ => p.hom)) := by
  change (level F p n).hom ≫ limit.π (power (Arrow.mk (F.map p.hom)) n) none =
    F.map (limit.π (power p n) none)
  rw [level, Iso.trans_hom, Category.assoc, HasLimit.isoOfNatIso_hom_π,
    preservesLimitIso_hom_π_assoc]
  exact Category.comp_id _

theorem level_natural {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n) :
    F.map (p.cechNerve.map g) ≫ (level F p n.unop.len).hom =
      (level F p m.unop.len).hom ≫ (Arrow.mk (F.map p.hom)).cechNerve.map g := by
  refine WidePullback.hom_ext (objs := fun _ : Fin (n.unop.len+1) => F.obj p.left)
    (fun _ => F.map p.hom) _ _ ?_ ?_
  · intro i
    change _ ≫ CechZero.proj (F.map p.hom) n.unop.len i = _ ≫ CechZero.proj _ _ i
    erw [Category.assoc, level_proj, ← F.map_comp, Category.assoc,
      Arrow.cechNerve_map, WidePullback.lift_π, WidePullback.lift_π]
    exact (level_proj F p _ _).symm
  · change _ ≫ CechZero.base (F.map p.hom) n.unop.len = _ ≫ CechZero.base _ _
    erw [Category.assoc, level_base, ← F.map_comp, Category.assoc,
      Arrow.cechNerve_map, WidePullback.lift_base, WidePullback.lift_base]
    exact (level_base F p _).symm

/-- Natural comparison of the full augmented simplicial diagrams. -/
def cechIso :
    (realize F).obj p.augmentedCechNerve ≅ (Arrow.mk (F.map p.hom)).augmentedCechNerve :=
  Comma.isoMk (NatIso.ofComponents (fun n => level F p n.unop.len)
    (fun g => level_natural F p g)) (Iso.refl _) (by
      ext n : 1
      exact (level_base F p n.unop.len).trans (Category.comp_id _).symm)

end Powers

section Rows

variable {D : Type*} [Category* D] {X Y : SimplicialObject.Augmented D}
    (P : Dᵒᵖ ⥤ Cx.{w})

/-- Pullback on a single Čech column along a diagram morphism. -/
def pullLevel (f : X ⟶ Y) (j : ℕ) : column P Y j ⟶ column P X j :=
  P.map (f.left.app (op ⦋j⦌)).op

theorem pullLevel_natural (f : X ⟶ Y) (j : ℕ) :
    pullLevel P f j ≫ horizontal P X j =
      horizontal P Y j ≫ pullLevel P f (j+1) := by
  have h := congrArg (ZArrow.act P) (boundary_natural f.left (j+1) j)
  rw [ZArrow.act_comp, ZArrow.act_comp, ZArrow.act_of, ZArrow.act_of] at h
  exact h.symm

theorem pullLevel_edge (f : X ⟶ Y) :
    P.map f.right.op ≫ edge P X = edge P Y ≫ pullLevel P f 0 := by
  change P.map f.right.op ≫ P.map (X.hom.app (op ⦋0⦌)).op =
    P.map (Y.hom.app (op ⦋0⦌)).op ≫ P.map (f.left.app (op ⦋0⦌)).op
  erw [← P.map_comp, ← P.map_comp]
  exact congrArg (fun u => P.map (Quiver.Hom.op u)) (SimplicialObject.Augmented.w₀ f).symm

variable (e : X ≅ Y)

/-- Isomorphism of cochain complexes in each degree. -/
def levelPullIso (j : ℕ) : column P Y j ≅ column P X j :=
  P.mapIso (((SimplicialObject.Augmented.drop.mapIso e).app (op ⦋j⦌)).op)

def basePullIso : P.obj (op Y.right) ≅ P.obj (op X.right) :=
  P.mapIso ((SimplicialObject.Augmented.point.mapIso e).op)

theorem level_natural_apply (j : ℕ) (q : ℤ) (x : (column P Y j).E q) :
    (horizontal P X j).f q ((pullLevel P e.hom j).f q x) =
      (pullLevel P e.hom (j+1)).f q ((horizontal P Y j).f q x) :=
  congrArg (fun u => u.f q x) (pullLevel_natural P e.hom j)

theorem edge_natural_apply (q : ℤ) (x : (P.obj (op Y.right)).E q) :
    (edge P X).f q ((P.map e.hom.right.op).f q x) =
      (pullLevel P e.hom 0).f q ((edge P Y).f q x) :=
  congrArg (fun u => u.f q x) (pullLevel_edge P e.hom)

include e in
theorem rowExact_iso (h : RowExact P Y) : RowExact P X := by
  constructor
  · intro q x hx
    obtain ⟨y, hy⟩ := h.first q ((pullLevel P e.inv 0).f q x) (by
      erw [level_natural_apply P e.symm, hx, map_zero])
    refine ⟨(P.map e.hom.right.op).f q y, ?_⟩
    rw [edge_natural_apply P e, hy]
    exact Cx.iso_inv_hom_apply (levelPullIso P e 0) x
  · intro j q x hx
    obtain ⟨y, hy⟩ := h.next j q ((pullLevel P e.inv (j+1)).f q x) (by
      erw [level_natural_apply P e.symm, hx, map_zero])
    refine ⟨(pullLevel P e.hom j).f q y, ?_⟩
    rw [level_natural_apply P e, hy]
    exact Cx.iso_inv_hom_apply (levelPullIso P e (j+1)) x

include e in
theorem kernelAcyclic_iso (h : EdgeKernelAcyclic P Y) : EdgeKernelAcyclic P X := by
  intro i j hij x hx he
  obtain ⟨y, hy, h0⟩ := h hij _ (hx.map (P.map e.inv.right.op)) (by
    erw [edge_natural_apply P e.symm, he, map_zero])
  refine ⟨(P.map e.hom.right.op).f i y, ?_, ?_⟩
  · rw [Cx.Hom.comm, hy]
    exact Cx.iso_inv_hom_apply (basePullIso P e) x
  · rw [edge_natural_apply P e, h0, map_zero]

end Rows

section Comparison

variable (R : Type) [AddCommGroup R] (X : SimplicialObject.Augmented C)

/-- The horizontal differential is the same alternating sum before
and after applying the realization functor. -/
theorem horizontal_realize (j : ℕ) :
    horizontal (via F R) X j = horizontal (via (𝟭 TopCat) R) ((realize F).obj X) j := by
  rw [horizontal, horizontal, act_boundary_succ, act_boundary_succ]
  rfl

theorem rowExact_realize
    (h : RowExact (via (𝟭 TopCat) R) ((realize F).obj X)) :
    RowExact (via F R) X := by
  constructor
  · intro q x hx
    rw [horizontal_realize] at hx
    exact h.first q x hx
  · intro j q x hx
    rw [horizontal_realize] at hx ⊢
    exact h.next j q x hx

theorem kernelAcyclic_realize
    (h : EdgeKernelAcyclic (via (𝟭 TopCat) R) ((realize F).obj X)) :
    EdgeKernelAcyclic (via F R) X := h

end Comparison

variable (R : Type) [Ring R] (a : ℤ) (X : SimplicialObject.Augmented C)

/-- Descent as soon as the realized diagram is an augmented Čech nerve
of a map with local sections, up to a specified isomorphism. -/
theorem bijective_of_realized_cech {E B : TopCat.{0}} (p : E ⟶ B)
    (e : (realize F).obj X ≅ (Arrow.mk p).augmentedCechNerve)
    (h : CechZero.HasLocalSections p) :
    Function.Bijective (comparisonS F R a X) :=
  bijective_comparisonS X F R a
    (rowExact_realize F R X (rowExact_iso _ e (CechRows.rowExact p R)))
    (kernelAcyclic_realize F R X (kernelAcyclic_iso _ e (LocalSections.edgeKernelAcyclic p h R)))

variable [HasFiniteLimits C] [PreservesFiniteLimits F]

/-- Descent for any finite-limit-preserving realization of a Čech diagram. -/
theorem bijective_of_cech (p : Arrow C) (e : X ≅ p.augmentedCechNerve)
    (h : CechZero.HasLocalSections (F.map p.hom)) :
    Function.Bijective (comparisonS F R a X) :=
  bijective_of_realized_cech F R a X (F.map p.hom)
    ((realize F).mapIso e ≪≫ cechIso F p) h

/-- In particular, the canonical Čech nerve computes the cohomology of
the realized base if the realized arrow has local sections. -/
def cechEquiv (p : Arrow C) (h : CechZero.HasLocalSections (F.map p.hom)) :
    cohom R (F.obj p.right) a ≃ₗ[R] HS F R p.cechNerve a :=
  LinearEquiv.ofBijective (comparisonS F R a p.augmentedCechNerve)
    (bijective_of_cech F R a _ p (Iso.refl _) h)

end StackMHS.Descent.Realization
