module

public import StackMHS.Boundary.RelativeGroupoidProper
public import StackMHS.Hodge.QuotientNatural

/-!
# Localization with ordinary terms on actual fppf quotients

The ambient and boundary groups are values of the contravariant stack
functor, independent of the chosen atlas. The first term uses compact
supports defined by the equivariant compactifying pair. No assertion
about presentation independence of compact supports in general is made.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Betti StackMHS.SFTStack

universe w

namespace StackMHS.FiniteAction

variable {B : BigFppfSite.{0}} {G K : Type} [Group G] [Finite G] [Field K]
    (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))
    {U X : SchFT K} [Nonempty (Compactification U)] (hU : B.Contains U.X)
    (a : G →* End U) {A : Compactification U} (r : A.Action a)
    (hA : B.Contains A.ambient.X) (hD : B.Contains A.boundary.X)

/-- Relative projection with ordinary target the stack of the ambient action. -/
def stackToAmbient :
    compactlySupported s i a ⟶ H s i (stack.{w} hS hA r.ambient) :=
  toAmbient s i a r ≫ (stackGroupoid s i hS hA r.ambient).inv

/-- The coboundary from ordinary cohomology of the boundary stack. -/
def stackFromBoundary ⦃i j : ℤ⦄ (e : i + 1 = j) :
    H s i (stack.{w} hS hD r.boundary) ⟶ compactlySupported s j a :=
  (stackGroupoid s i hS hD r.boundary).hom ≫ fromBoundary s a r e

@[reassoc] theorem stackToAmbient_groupoid :
    stackToAmbient.{w} s i hS a r hA ≫ (stackGroupoid.{w} s i hS hA r.ambient).hom =
      toAmbient s i a r := by
  rw [stackToAmbient, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc] theorem stackToAmbient_restriction :
    stackToAmbient.{w} s i hS a r hA ≫ stackRestriction.{w} s i hS hA r.ambient =
      supportRestriction s i a ≫ (compactSupportIso s i U A).hom ≫
        MHSCat.ofHom (relativeProjection s i A.inclusion) := by
  rw [stackRestriction, ← Category.assoc, stackToAmbient_groupoid, toAmbient_restriction]

@[reassoc] theorem stackFromBoundary_restriction {j : ℤ} (e : i + 1 = j) :
    stackFromBoundary.{w} s hS a r hD e ≫ supportRestriction s j a =
      stackRestriction.{w} s i hS hD r.boundary ≫
        MHSCat.ofHom (relativeDelta s i A.inclusion e) ≫ (compactSupportIso s j U A).inv := by
  rw [stackFromBoundary, Category.assoc, fromBoundary_restriction, stackRestriction, Category.assoc]

/-- The comparison with extension by zero through forgetting supports on
the ambient stack is an equality of maps in mixed Hodge structures. -/
@[reassoc] theorem supportOpen_stackForget [Nonempty (Compactification A.ambient)] :
    supportOpen s i a r.ambient A.j (fun g => (r.comm g).symm) ≫
      stackForget.{w} s i hS hA r.ambient = stackToAmbient.{w} s i hS a r hA := by
  rw [stackForget, ← Category.assoc, supportOpen_forget, stackToAmbient]

/-- Compatibility of the two connecting maps. -/
@[reassoc] theorem stackForget_stackFromBoundary [Nonempty (Compactification A.ambient)]
    [Nonempty (Compactification A.boundary)] {j : ℤ} (e : i + 1 = j) :
    stackForget.{w} s i hS hD r.boundary ≫ stackFromBoundary.{w} s hS a r hD e =
      supportDelta s a r.boundary r.ambient A.j A.inclusion A.range_inclusion
        (fun g => (r.comm g).symm) r.boundary_comm e := by
  rw [stackForget, stackFromBoundary, Category.assoc, Iso.inv_hom_id_assoc, supportDelta_forget]

/-- The actual restriction along the closed boundary of the fppf quotients. -/
abbrev stackBoundaryPull :
    H s i (stack.{w} hS hA r.ambient) ⟶ H s i (stack.{w} hS hD r.boundary) :=
  (ordinary s i).map (stackMap.{w} hS hD hA r.boundary r.ambient (MonoidHom.id G)
    A.inclusion r.boundary_comm).op

/-- The long exact sequence on stack cohomology for an equivariant
compactification. All maps preserve the two filtrations strictly. -/
theorem stackCompactificationLongExact :
    MHSCat.LongExact (fun i => stackToAmbient.{w} s i hS a r hA)
      (fun i => stackBoundaryPull.{w} s i hS a r hA hD)
      (stackFromBoundary.{w} s hS a r hD) :=
  MHSCat.LongExact.of_iso _ _ _ _ _ _
    (fun _ => Iso.refl _) (fun i => stackGroupoid.{w} s i hS hA r.ambient)
    (fun i => stackGroupoid.{w} s i hS hD r.boundary)
    (fun i => (stackToAmbient_groupoid.{w} s i hS a r hA).trans (Category.id_comp _).symm)
    (fun i => stackGroupoid_natural.{w} s i hS hD hA r.boundary r.ambient
      (MonoidHom.id G) A.inclusion r.boundary_comm)
    (fun _ => Category.comp_id _)
    (compactificationLongExact s a r)

/-- The stack map induced by the original equivariant open immersion. -/
abbrev stackOpenPull :
    H s i (stack.{w} hS hA r.ambient) ⟶ H s i (stack.{w} hS hU a) :=
  (ordinary s i).map (stackMap.{w} hS hU hA a r.ambient (MonoidHom.id G)
    A.j (fun g => (r.comm g).symm)).op

/-- Forget supports by projection to any compactification, followed by
ordinary pullback along the open morphism of quotient stacks. -/
@[reassoc] theorem stackForget_eq :
    stackToAmbient.{w} s i hS a r hA ≫ stackOpenPull.{w} s i hS hU a r hA =
      stackForget.{w} s i hS hU a := by
  apply (cancel_mono (stackGroupoid.{w} s i hS hU a).hom).mp
  rw [Category.assoc, stackOpenPull, stackGroupoid_natural, ← Category.assoc,
    stackToAmbient_groupoid, forgetCompact_eq,
    stackForget, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Restricting the extension by zero along any equivariant open gives
the map forgetting supports on the source quotient. -/
@[reassoc] theorem supportOpen_stack_restrict [Nonempty (Compactification X)]
    (hX : B.Contains X.X) (c : G →* End X) (u : U ⟶ X) [IsOpenImmersion u.hom]
    (e : ∀ g, (a g).asHom ≫ u = u ≫ (c g).asHom) :
    supportOpen s i a c u e ≫ stackForget.{w} s i hS hX c ≫
      (ordinary s i).map (stackMap.{w} hS hU hX a c (MonoidHom.id G) u e).op =
      stackForget.{w} s i hS hU a := by
  apply (cancel_mono (stackGroupoid.{w} s i hS hU a).hom).mp
  rw [Category.assoc, Category.assoc, stackGroupoid_natural, stackForget, stackForget,
    Category.assoc, Iso.inv_hom_id_assoc, supportOpen_restrict, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end StackMHS.FiniteAction
