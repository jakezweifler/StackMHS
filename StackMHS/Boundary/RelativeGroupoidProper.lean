module

public import StackMHS.Boundary.RelativeGroupoidForget
public import StackMHS.Hodge.LocalizationProper

/-!
# Compactifying groupoid pairs realize the localization maps

Restriction to the underlying scheme compares extension by zero, proper
pullback, and the connecting map. For an equivariant compactification
the two previously constructed long exact sequences agree via forgetting
supports on the two proper terms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open StackMHS.Betti StackMHS.GroupoidBetti

namespace StackMHS.FiniteAction

variable {G H K : Type} [Group G] [Finite G] [Group H] [Finite H] [Field K]
    (s : K →+* ℂ) (i : ℤ)
    {U X Z : SchFT K} [Nonempty (Compactification U)] [Nonempty (Compactification X)]
    [Nonempty (Compactification Z)]
    (a : G →* End U) (b : G →* End Z) (c : G →* End X)
    (u : U ⟶ X) [IsOpenImmersion u.hom] (z : Z ⟶ X) [IsClosedImmersion z.hom]
    (h : Set.range z.hom = (Set.range u.hom)ᶜ)
    (eu : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom)
    (ez : ∀ g, (b g).asHom ≫ z = z ≫ (c g).asHom)

@[reassoc] theorem supportPull_restriction (t : H →* End X)
    (φ : G →* H) (f : U ⟶ X) [IsProper f.hom]
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (t (φ g)).asHom) :
    supportPull s i a t φ f e ≫ supportRestriction s i a =
      supportRestriction s i t ≫ properPull s i f := by
  rw [supportRestriction, ← Category.assoc, supportPull_invariants, Category.assoc]
  rfl

@[reassoc] theorem supportOpen_restriction :
    supportOpen s i a c u eu ≫ supportRestriction s i c =
      supportRestriction s i a ≫ openPush s i u := by
  rw [supportRestriction, ← Category.assoc, supportOpen_invariants, Category.assoc]
  rfl

@[reassoc] theorem supportDelta_restriction {j : ℤ} (e : i + 1 = j) :
    supportDelta s a b c u z h eu ez e ≫ supportRestriction s j a =
      supportRestriction s i b ≫ localizationDelta s u z h e := by
  rw [supportRestriction, ← Category.assoc, supportDelta_invariants, Category.assoc]
  rfl

/-- Extension by zero, forgetting supports and pulling back along the
actual open groupoid map recover the original class without supports. -/
@[reassoc] theorem supportOpen_restrict :
    supportOpen s i a c u eu ≫ forgetCompact s i c ≫
        pull s i (hom a c (MonoidHom.id G) u eu) = forgetCompact s i a := by
  apply (cancel_mono (restriction s i a)).mp
  rw [Category.assoc, Category.assoc, restriction_naturality,
    forgetCompact_restriction_assoc, supportOpen_restriction_assoc,
    Betti.openPush_restrict, forgetCompact_restriction]

variable {A : Compactification U} (r : A.Action a)
    [Nonempty (Compactification A.ambient)]

/-- The first square of the comparison of long exact sequences commutes. -/
@[reassoc] theorem supportOpen_forget :
    supportOpen s i a r.ambient A.j (fun g => (r.comm g).symm) ≫
      forgetCompact s i r.ambient = toAmbient s i a r := by
  apply (cancel_mono (restriction s i r.ambient)).mp
  rw [Category.assoc, forgetCompact_restriction, ← Category.assoc, supportOpen_restriction,
    Category.assoc, A.openPush_forget, toAmbient_restriction]

variable [Nonempty (Compactification A.boundary)]

omit [Nonempty (Compactification U)] in
/-- The middle square uses the honest action-groupoid map on the boundary. -/
@[reassoc] theorem supportPull_forget :
    supportPull s i r.boundary r.ambient (MonoidHom.id G) A.inclusion r.boundary_comm ≫
        forgetCompact s i r.boundary =
      forgetCompact s i r.ambient ≫ pull s i
        (hom r.boundary r.ambient (MonoidHom.id G) A.inclusion r.boundary_comm) :=
  forgetCompact_naturality s i r.boundary r.ambient (MonoidHom.id G) A.inclusion r.boundary_comm

/-- The last square commutes with the same convention on connecting maps,
including the transition between simplicial cutoffs. -/
@[reassoc] theorem supportDelta_forget {j : ℤ} (e : i + 1 = j) :
    supportDelta s a r.boundary r.ambient A.j A.inclusion A.range_inclusion
        (fun g => (r.comm g).symm) r.boundary_comm e =
      forgetCompact s i r.boundary ≫ fromBoundary s a r e := by
  apply (cancel_mono (supportRestriction s j a)).mp
  rw [supportDelta_restriction, Category.assoc, fromBoundary_restriction,
    ← Category.assoc, forgetCompact_restriction, Category.assoc]
  have h := A.localizationDelta_compactSupportIso s e
  have h' := congrArg (· ≫ (compactSupportIso s j U A).inv) h
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
  exact congrArg (supportRestriction s i r.boundary ≫ ·)
    (h'.trans (Category.assoc (forgetSupport s i A.boundary)
      (MHSCat.ofHom (relativeDelta s i A.inclusion e)) (compactSupportIso s j U A).inv))

end StackMHS.FiniteAction
