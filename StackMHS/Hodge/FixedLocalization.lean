module

public import StackMHS.Hodge.EquivariantCompactSupport
public import StackMHS.Hodge.FixedExact
public import StackMHS.Hodge.LocalizationNatural
public import StackMHS.Hodge.SupportBaseChange

/-!
# Localization on the invariant part of compact supports

For a finite group acting on an open-closed decomposition, extension
by zero and the connecting homomorphism are equivariant by proper base
change and naturality. Restricting the localization sequence to the fixed
mixed Hodge substructures preserves exactness.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

attribute [local instance] action_isProper action_isIso

variable {G K : Type} [Group G] [Field K] [Geo.Mixed]
    (s : K →+* ℂ) (i : ℤ) {U Z X : SchFT K}
    [Nonempty (Compactification U)] [Nonempty (Compactification Z)]
    [Nonempty (Compactification X)]
    (a : G →* End U) (b : G →* End Z) (c : G →* End X)
    (u : U ⟶ X) [IsOpenImmersion u.hom] (z : Z ⟶ X) [IsClosedImmersion z.hom]
    (h : Set.range z.hom = (Set.range u.hom)ᶜ)
    (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom)
    (ez : ∀ g, (b g).asHom ≫ z = z ≫ (c g).asHom)

include eu in
theorem openPush_action (g : G) (x : compactSupport s i U) :
    MHSCat.hom (openPush s i u) (compactAction s i a g x) =
      compactAction s i c g (MHSCat.hom (openPush s i u) x) :=
  congrArg (fun t => MHSCat.hom t x)
    (openPush_properPull s i u u (a g⁻¹).asHom (c g⁻¹).asHom
      (IsPullback.of_vert_isIso ⟨congrArg SFT.Hom.hom (eu g⁻¹).symm⟩)).symm

include ez in
theorem closedPull_action (g : G) (x : compactSupport s i X) :
    MHSCat.hom (properPull s i z) (compactAction s i c g x) =
      compactAction s i b g (MHSCat.hom (properPull s i z) x) :=
  (compactAction_pull s i b c (MonoidHom.id G) z ez g x).symm

include eu ez in
theorem localizationDelta_action {i j : ℤ} (e : i + 1 = j) (g : G) (x : compactSupport s i Z) :
    MHSCat.hom (localizationDelta s u z h e) (compactAction s i b g x) =
      compactAction s j a g (MHSCat.hom (localizationDelta s u z h e) x) :=
  congrArg (fun t => MHSCat.hom t x)
    (localizationDelta_natural s (b g⁻¹).asHom (ez g⁻¹).symm (a g⁻¹).asHom (eu g⁻¹).symm h h e)

variable [Finite G]

def invariantOpenPush (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom) :
    MHSCat.of (compactInvariants s i a) ⟶ MHSCat.of (compactInvariants s i c) :=
  MHSCat.ofHom ((MHSCat.hom (openPush s i u)).fixed _ _
    (compactAction_isSub s i a) (compactAction_isSub s i c) (openPush_action s i a c u eu))

def invariantDelta (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom)
    (ez : ∀ g, (b g).asHom ≫ z = z ≫ (c g).asHom) ⦃i j : ℤ⦄ (e : i + 1 = j) :
    MHSCat.of (compactInvariants s i b) ⟶ MHSCat.of (compactInvariants s j a) :=
  MHSCat.ofHom ((MHSCat.hom (localizationDelta s u z h e)).fixed _ _
    (compactAction_isSub s i b) (compactAction_isSub s j a)
    (localizationDelta_action s a b c u z h eu ez e))

/-- The localization long exact sequence of invariant compact supports. -/
theorem invariantLocalization :
    MHSCat.LongExact (fun i => invariantOpenPush s i a c u eu)
      (fun i => invariantProperPull s i b c (MonoidHom.id G) z ez)
      (invariantDelta s a b c u z h eu ez) where
  left {i j} e :=
    MHS.Hom.fixed_exact (MHSCat.hom (localizationDelta s u z h e)) _ _
      (compactAction_isSub s i b) (compactAction_isSub s j a)
      (localizationDelta_action s a b c u z h eu ez e)
      (MHSCat.hom (openPush s j u)) _ (compactAction_isSub s j c) (openPush_action s j a c u eu)
      ((localization s u z h).left e)
  mid i :=
    MHS.Hom.fixed_exact (MHSCat.hom (openPush s i u)) _ _
      (compactAction_isSub s i a) (compactAction_isSub s i c) (openPush_action s i a c u eu)
      (MHSCat.hom (properPull s i z)) _ (compactAction_isSub s i b) (closedPull_action s i b c z ez)
      ((localization s u z h).mid i)
  right {i j} e :=
    MHS.Hom.fixed_exact (MHSCat.hom (properPull s i z)) _ _
      (compactAction_isSub s i c) (compactAction_isSub s i b) (closedPull_action s i b c z ez)
      (MHSCat.hom (localizationDelta s u z h e)) _ (compactAction_isSub s j a)
      (localizationDelta_action s a b c u z h eu ez e)
      ((localization s u z h).right e)

omit [Finite G] in
/-- Forgetting supports intertwines the two inverse pullback actions. -/
theorem forgetSupport_action (g : G) (x : compactSupport s i U) :
    MHSCat.hom (forgetSupport s i U) (compactAction s i a g x) =
      singularAction s i a g (MHSCat.hom (forgetSupport s i U) x) :=
  congrArg (fun t => MHSCat.hom t x) (forgetSupport_natural s i (a g⁻¹).asHom)

/-- Forget supports on invariant classes. -/
def invariantForget :
    MHSCat.of (compactInvariants s i a) ⟶ MHSCat.of (singularInvariants s i a) :=
  MHSCat.ofHom ((MHSCat.hom (forgetSupport s i U)).fixed _ _
    (compactAction_isSub s i a) (singularAction_isSub s i a) (forgetSupport_action s i a))

theorem invariantForget_proper [IsProper U.π] : IsIso (invariantForget s i a) := by
  have hf : IsIso (forgetSupport s i U) := by
    rw [forgetSupport_proper]
    infer_instance
  exact (MHSCat.isIso_iff_bijective _).mpr
    ((MHSCat.hom (forgetSupport s i U)).fixed_bijective _ _
      (compactAction_isSub s i a) (singularAction_isSub s i a) (forgetSupport_action s i a)
      ((MHSCat.isIso_iff_bijective _).mp hf))

end StackMHS.Betti
