module

public import StackMHS.Hodge.SingularAction
public import StackMHS.Hodge.ProperPull

/-!
# Finite group actions on compact supports

The left action uses proper pullback along inverse automorphisms. It is
defined on the canonical compact-support model and its invariant part is
a rational mixed Hodge substructure.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

open scoped Compactification.Extension

variable {G K : Type} [Group G] [Field K] {U : SchFT K}

theorem action_isIso (a : G →* CategoryTheory.End U) (g : G) : IsIso (a g).asHom :=
  (CategoryTheory.isUnit_iff_isIso _).mp ((Group.isUnit g).map a)

theorem action_isProper (a : G →* CategoryTheory.End U) (g : G) :
    IsProper (a g).asHom.hom := by
  have := action_isIso a g
  infer_instance

attribute [local instance] action_isProper

variable [Geo.Mixed] [Nonempty (Compactification U)] (s : K →+* ℂ) (i : ℤ)
  (a : G →* CategoryTheory.End U)

/-- A congruence lemma that avoids rewriting the proof of properness. -/
private theorem pull_congr {f g : U ⟶ U} [IsProper f.hom] [IsProper g.hom] (h : f = g) :
    properPull s i f = properPull s i g := by subst g; rfl

/-- The action on compactly supported cohomology by inverse pullback. -/
def compactAction : Representation ℚ G (compactSupport s i U) where
  toFun g := (MHSCat.hom (properPull s i (a g⁻¹).asHom)).toLinearMap
  map_one' := by
    have h : (a (1 : G)⁻¹).asHom = 𝟙 _ := by rw [inv_one, map_one]; rfl
    rw [pull_congr s i h, properPull_id]
    rfl
  map_mul' g h := by
    have e : (a (g * h)⁻¹).asHom = (a g⁻¹).asHom ≫ (a h⁻¹).asHom := by
      rw [mul_inv_rev, map_mul]; rfl
    rw [pull_congr s i e, properPull_comp]
    rfl

@[simp] theorem compactAction_apply (g : G) :
    compactAction s i a g =
      (MHSCat.hom (properPull s i (a g⁻¹).asHom)).toLinearMap := rfl

theorem compactAction_mem (x : compactSupport s i U) :
    x ∈ (compactAction s i a).invariants ↔
      ∀ g, MHSCat.hom (properPull s i (a g).asHom) x = x := by
  rw [Representation.mem_invariants]
  constructor
  · intro h g
    have he := h g⁻¹
    rw [compactAction_apply] at he
    simpa only [inv_inv] using he
  · exact fun h g => h g⁻¹

variable [Finite G]

/-- Invariant compactly supported classes form a sub-MHS. -/
theorem compactAction_isSub :
    (compactSupport s i U).str.IsSub (compactAction s i a).invariants :=
  (compactSupport s i U).str.isSub_invariants (compactAction s i a)
    (fun g => MHSCat.hom (properPull s i (a g⁻¹).asHom)) (fun _ => rfl)

/-- The fixed substructure of the canonical compact-support model. -/
abbrev compactInvariants : MHS (compactAction s i a).invariants :=
  (compactAction_isSub s i a).sub

end StackMHS.Betti
