module

public import StackMHS.Boundary.RelativeGroupoid
public import StackMHS.Hodge.PresentationPairExact

/-!
# Compactly supported localization for the Stacks action groupoids

The relative compactification realizes a functor for proper equivariant
maps, with change of group, and the localization sequence of an invariant
open-closed decomposition. The relative long exact sequence of the
compactifying pair gives a second calculation of the same object.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory StackMHS.Betti
open scoped StackMHS.Compactification.Extension

namespace StackMHS.FiniteAction

variable {K G H L : Type} [Field K] [Group G] [Finite G] [Group H] [Finite H]
    [Group L] [Finite L] (s : K →+* ℂ) (i : ℤ)
    {U V W : SchFT K} [Nonempty (Compactification U)]
    [Nonempty (Compactification V)] [Nonempty (Compactification W)]
    (a : G →* End U) (b : H →* End V) (φ : G →* H) (f : U ⟶ V) [IsProper f.hom]
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

@[simp] theorem supportPull_id :
    supportPull s i a a (MonoidHom.id G) (𝟙 U) (fun _ => by simp) = 𝟙 _ := by
  rw [supportPull, invariantProperPull_id, Category.id_comp, Iso.hom_inv_id]

@[reassoc] theorem supportPull_comp (c : L →* End W) (ψ : H →* L) (k : V ⟶ W)
    [IsProper k.hom] (d : ∀ h, (b h).asHom ≫ k = k ≫ (c (ψ h)).asHom) :
    supportPull s i b c ψ k d ≫ supportPull s i a b φ f e =
      supportPull s i a c (ψ.comp φ) (f ≫ k) (ActionNerve.equivariant_comp φ f a b c ψ k d e) := by
  apply (cancel_mono (invariantSupportIso s i a).hom).mp
  rw [Category.assoc, supportPull_invariants, ← Category.assoc, supportPull_invariants,
    supportPull_invariants, Category.assoc, invariantProperPull_comp]

section Localization

variable {Z X : SchFT K} [Nonempty (Compactification Z)] [Nonempty (Compactification X)]
    (z₀ : G →* End Z) (x₀ : G →* End X)
    (u : U ⟶ X) [IsOpenImmersion u.hom] (z : Z ⟶ X) [IsClosedImmersion z.hom]
    (h : Set.range z.hom = (Set.range u.hom)ᶜ)
    (eu : ∀ g, (a g).asHom ≫ u = u ≫ (x₀ g).asHom)
    (ez : ∀ g, (z₀ g).asHom ≫ z = z ≫ (x₀ g).asHom)

def supportOpen (eu : ∀ g, (a g).asHom ≫ u = u ≫ (x₀ g).asHom) :
    compactlySupported s i a ⟶ compactlySupported s i x₀ :=
  (invariantSupportIso s i a).hom ≫ invariantOpenPush s i a x₀ u eu ≫
    (invariantSupportIso s i x₀).inv

@[reassoc] theorem supportOpen_invariants :
    supportOpen s i a x₀ u eu ≫ (invariantSupportIso s i x₀).hom =
      (invariantSupportIso s i a).hom ≫ invariantOpenPush s i a x₀ u eu := by
  rw [supportOpen, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def supportDelta (eu : ∀ g, (a g).asHom ≫ u = u ≫ (x₀ g).asHom)
    (ez : ∀ g, (z₀ g).asHom ≫ z = z ≫ (x₀ g).asHom) ⦃i j : ℤ⦄ (e : i + 1 = j) :
    compactlySupported s i z₀ ⟶ compactlySupported s j a :=
  (invariantSupportIso s i z₀).hom ≫ invariantDelta s a z₀ x₀ u z h eu ez e ≫
    (invariantSupportIso s j a).inv

@[reassoc] theorem supportDelta_invariants {i j : ℤ} (e : i + 1 = j) :
    supportDelta s a z₀ x₀ u z h eu ez e ≫ (invariantSupportIso s j a).hom =
      (invariantSupportIso s i z₀).hom ≫ invariantDelta s a z₀ x₀ u z h eu ez e := by
  rw [supportDelta, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem supportLocalization :
    MHSCat.LongExact (fun i => supportOpen s i a x₀ u eu)
      (fun i => supportPull s i z₀ x₀ (MonoidHom.id G) z ez)
      (supportDelta s a z₀ x₀ u z h eu ez) :=
  MHSCat.LongExact.of_iso _ _ _ _ _ _
    (fun i => invariantSupportIso s i a) (fun i => invariantSupportIso s i x₀)
    (fun i => invariantSupportIso s i z₀)
    (fun i => supportOpen_invariants s i a x₀ u eu)
    (fun i => supportPull_invariants s i z₀ x₀ (MonoidHom.id G) z ez)
    (fun e => supportDelta_invariants s a z₀ x₀ u z h eu ez e)
    (invariantLocalization s a z₀ x₀ u z h eu ez)

end Localization

variable {A : Compactification U} (r : A.Action a)

/-- Project from a compactifying pair to the ordinary groupoid of its
ambient space. -/
def toAmbient : compactlySupported s i a ⟶ GroupoidBetti.cohomology s i (groupoid r.ambient) :=
  (compactificationIso s i a r).hom ≫ Presentation.Pair.projection s i r.presentationPair

/-- Connecting map from ordinary cohomology of the proper boundary. -/
def fromBoundary ⦃i j : ℤ⦄ (e : i + 1 = j) :
    GroupoidBetti.cohomology s i (groupoid r.boundary) ⟶ compactlySupported s j a :=
  Presentation.Pair.connecting s i r.presentationPair e ≫ (compactificationIso s j a r).inv

/-- The ambient space and boundary in this sequence are ordinary groupoid
presentations. Their middle map is the actual groupoid homomorphism on
the closed inclusion. -/
theorem compactificationLongExact :
    MHSCat.LongExact (fun i => toAmbient s i a r)
      (fun i => GroupoidBetti.pull s i
        (hom r.boundary r.ambient (MonoidHom.id G) A.inclusion r.boundary_comm))
      (fromBoundary s a r) :=
  MHSCat.LongExact.of_iso _ _ _ _ _ _
    (fun i => compactificationIso s i a r) (fun _ => Iso.refl _) (fun _ => Iso.refl _)
    (fun _ => Category.comp_id _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun e => by
      change (Presentation.Pair.connecting s _ r.presentationPair e ≫
        (compactificationIso s _ a r).inv) ≫ (compactificationIso s _ a r).hom = 𝟙 _ ≫ _
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp])
    (Presentation.Pair.longExact s r.presentationPair)

end StackMHS.FiniteAction
