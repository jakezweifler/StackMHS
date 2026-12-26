module

public import StackMHS.Geometry.EquivariantCompactification
public import StackMHS.Hodge.CompactAction
public import StackMHS.Hodge.Factor

/-!
# Proper pullbacks between invariant compact-support structures

Allow a homomorphism of groups as well as a proper equivariant map of
schemes. On a stable compactification, the action agrees with pullback
on relative cohomology of the ambient scheme and its closed complement.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open scoped StackMHS.Compactification.Extension

namespace StackMHS.Betti

attribute [local instance] action_isProper

variable {K G H L : Type} [Field K] [Group G] [Group H] [Group L] [Geo.Mixed]
    (s : K →+* ℂ) (i : ℤ) {U V W : SchFT K}
    [Nonempty (Compactification U)] [Nonempty (Compactification V)]
    [Nonempty (Compactification W)]
    (a : G →* End U) (b : H →* End V) (φ : G →* H) (f : U ⟶ V) [IsProper f.hom]
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

private theorem pull_eq {f g : U ⟶ V} [IsProper f.hom] [IsProper g.hom] (h : f = g) :
    properPull s i f = properPull s i g := by subst g; rfl

include e in
@[reassoc] theorem properPull_equivariant (g : G) :
    properPull s i f ≫ properPull s i (a g).asHom =
      properPull s i (b (φ g)).asHom ≫ properPull s i f := by
  rw [← properPull_comp, ← properPull_comp]
  exact pull_eq s i (e g)

include e in
theorem compactAction_pull (g : G) (x : compactSupport s i V) :
    compactAction s i a g (MHSCat.hom (properPull s i f) x) =
      MHSCat.hom (properPull s i f) (compactAction s i b (φ g) x) := by
  rw [compactAction_apply, compactAction_apply, ← map_inv]
  exact congrArg (fun k => MHSCat.hom k x) (properPull_equivariant s i a b φ f e g⁻¹)

include e in
theorem compactAction_pull_mem (x : compactSupport s i V)
    (hx : x ∈ (compactAction s i b).invariants) :
    MHSCat.hom (properPull s i f) x ∈ (compactAction s i a).invariants := by
  intro g
  rw [compactAction_pull s i a b φ f e, hx (φ g)]

variable [Finite G] [Finite H] [Finite L]

/-- The proper map on invariant compact-support classes. -/
def invariantProperPull (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    MHSCat.of (compactInvariants s i b) ⟶ MHSCat.of (compactInvariants s i a) :=
  MHSCat.ofHom (((MHSCat.hom (properPull s i f)).comp
    (compactAction_isSub s i b).inclusion).liftSub (compactAction_isSub s i a) (by
      rintro _ ⟨x, rfl⟩
      exact compactAction_pull_mem s i a b φ f e x.val x.property))

@[reassoc] theorem invariantProperPull_inclusion :
    invariantProperPull s i a b φ f e ≫ MHSCat.ofHom (compactAction_isSub s i a).inclusion =
      MHSCat.ofHom (compactAction_isSub s i b).inclusion ≫ properPull s i f := rfl

@[simp] theorem invariantProperPull_id :
    invariantProperPull s i a a (MonoidHom.id G) (𝟙 U) (fun _ => by simp) = 𝟙 _ := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change MHSCat.hom (properPull s i (𝟙 U)) x.val = x.val
  rw [properPull_id]
  rfl

@[reassoc] theorem invariantProperPull_comp (c : L →* End W) (ψ : H →* L) (k : V ⟶ W)
    [IsProper k.hom] (d : ∀ h, (b h).asHom ≫ k = k ≫ (c (ψ h)).asHom) :
    invariantProperPull s i b c ψ k d ≫ invariantProperPull s i a b φ f e =
      invariantProperPull s i a c (ψ.comp φ) (f ≫ k) (fun g => by
        rw [← Category.assoc, e, Category.assoc, d, Category.assoc]; rfl) := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subtype.ext (congrArg (fun t => MHSCat.hom t x.val) (properPull_comp s i f k).symm)

end StackMHS.Betti

namespace StackMHS.Compactification.Action

open StackMHS.Betti

attribute [local instance] action_isProper

variable {K G : Type} [Field K] [Group G] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
  {U : SchFT K} [Nonempty (Compactification U)] {A : Compactification U}
  {a : G →* End U} (r : Action A a)

/-- The canonical compact-support comparison intertwines the actions. -/
@[reassoc] theorem support_equivariant (g : G) :
    properPull s i (a g).asHom ≫ (compactSupportIso s i U A).hom =
      (compactSupportIso s i U A).hom ≫ MHSCat.ofHom
        (relativePull s i A.inclusion A.inclusion (r.ambient g).asHom
          (r.boundary g).asHom (r.boundary_comm g)) :=
  properPull_model s i (r.extend g)

end StackMHS.Compactification.Action
