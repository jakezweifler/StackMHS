module

public import StackMHS.Hodge.QuotientInterior
public import StackMHS.Descent.QuotientComparison

/-!
# Computing pullbacks between quotient stacks

The quotient map attached to a groupoid homomorphism is a morphism
of the chosen algebraic stacks. Its pullback on ordinary MHS agrees
with the direct pullback on the nerves. For finite group actions
this gives the usual restriction on invariant classes.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti

universe w

namespace StackMHS.SFTStack

variable {B : BigFppfSite.{0}}

section Presentation

private theorem lift_square {S : Scheme.{0}} [IsAffine S] {hS : B.Contains S}
    {X Y : SFTStack.{w} B S hS} (D : SchemeModel X.stack) (E : SchemeModel Y.stack)
    {P Q : Presentation.Localized S} (u : P ≅ D.localized) (v : Q ≅ E.localized)
    (a : P ⟶ Q) (f : X ⟶ Y)
    (e : u.hom ≫ represented D E f = a ≫ v.hom) :
    (u ≪≫ fromModel X D).hom ≫ toPresentation.map f = a ≫ (v ≪≫ fromModel Y E).hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, fromModel_natural D E f,
    ← Category.assoc, e, Category.assoc]

variable {S : Scheme.{0}} [IsAffine S] (hS : B.Contains S) {G J : GroupoidScheme S}
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hV : B.Contains J.objects.left) (hA : B.Contains J.arrows.left)
    [Smooth G.source.left] [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Smooth J.source.left] [IsSFT J.objects.hom] [IsSFT J.arrows.hom]
    (a : GroupoidScheme.Hom G J)

/-- Comparison before applying the cohomology functor. -/
@[reassoc] theorem quotientIso_natural :
    (quotientIso.{w} hS hU hR).hom ≫ toPresentation.map (quotientMap.{w} hS hU hR hV hA a) =
      (Presentation.project S).map (show Presentation.of G ⟶ Presentation.of J from a) ≫
        (quotientIso.{w} hS hV hA).hom := by
  exact lift_square (X := quotient.{w} hS hU hR) (Y := quotient.{w} hS hV hA)
    (Descent.StackQuotient.model.{w} hS hU hR)
    (Descent.StackQuotient.model.{w} hS hV hA)
    (Descent.StackQuotient.modelIso.{w} hS hU hR) (Descent.StackQuotient.modelIso.{w} hS hV hA)
    ((Presentation.project S).map (show Presentation.of G ⟶ Presentation.of J from a))
    (quotientMap.{w} hS hU hR hV hA a)
    (Descent.StackQuotient.modelMap_naturality.{w} hS hU hR hV hA a)

end Presentation

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))
    {G J : GroupoidScheme (Sp K)}
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hV : B.Contains J.objects.left) (hA : B.Contains J.arrows.left)
    [Smooth G.source.left] [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Smooth J.source.left] [IsSFT J.objects.hom] [IsSFT J.arrows.hom]
    (a : GroupoidScheme.Hom G J)

/-- The stack pullback is computed by the simplicial map of groupoid nerves. -/
@[reassoc] theorem quotientCohomology_natural :
    (ordinary s i).map (quotientMap.{w} hS hU hR hV hA a).op ≫
        (quotientCohomology.{w} s i hS hU hR).hom =
      (quotientCohomology.{w} s i hS hV hA).hom ≫ GroupoidBetti.pull s i a := by
  have h := congrArg (fun f => (Presentation.localized s i).map (Quiver.Hom.op f))
    (quotientIso_natural.{w} hS hU hR hV hA a)
  dsimp only at h
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at h
  exact h.trans (congrArg ((quotientCohomology.{w} s i hS hV hA).hom ≫ ·)
    (Presentation.localized_map s i (show Presentation.of G ⟶ Presentation.of J from a)))

end StackMHS.SFTStack

namespace StackMHS.FiniteAction

open SFTStack

variable {B : BigFppfSite.{0}} {K G J : Type} [Field K] [Group G] [Finite G]
    [Group J] [Finite J] (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))
    {X Y : SchFT K} (hX : B.Contains X.X) (hY : B.Contains Y.X)
    (a : G →* End X) (b : J →* End Y) (φ : G →* J) (f : X ⟶ Y)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

@[reassoc] theorem stackGroupoid_natural :
    (ordinary s i).map (stackMap.{w} hS hX hY a b φ f e).op ≫
        (stackGroupoid.{w} s i hS hX a).hom =
      (stackGroupoid.{w} s i hS hY b).hom ≫ GroupoidBetti.pull s i (hom a b φ f e) :=
  quotientCohomology_natural.{w} (G := groupoid a) (J := groupoid b)
    s i hS hX (contains_arrows a hX) hY (contains_arrows b hY) (hom a b φ f e)

@[reassoc] theorem stackInvariants_natural :
    (ordinary s i).map (stackMap.{w} hS hX hY a b φ f e).op ≫
        (stackInvariants.{w} s i hS hX a).hom =
      (stackInvariants.{w} s i hS hY b).hom ≫
        MHSCat.ofHom (ActionNerve.invariantPull s i a b φ f e) := by
  change _ ≫ (stackGroupoid.{w} s i hS hX a).hom ≫ (invariantsIso s i a).hom =
    ((stackGroupoid.{w} s i hS hY b).hom ≫ (invariantsIso s i b).hom) ≫ _
  rw [← Category.assoc, stackGroupoid_natural, Category.assoc, invariantsIso_naturality,
    Category.assoc]

/-- On the underlying classes the formula is the familiar scheme pullback. -/
theorem stackInvariants_apply (y : H s i (stack.{w} hS hY b)) :
    (MHSCat.hom (stackInvariants.{w} s i hS hX a).hom
      (MHSCat.hom ((ordinary s i).map (stackMap.{w} hS hX hY a b φ f e).op) y)).val =
    singularPull s i f (MHSCat.hom (stackInvariants.{w} s i hS hY b).hom y).val :=
  congrArg Subtype.val (congrArg (fun u => MHSCat.hom u y)
    (stackInvariants_natural.{w} s i hS hX hY a b φ f e))

/-- Equality of pullbacks on the actual MHS after restricting to the scheme. -/
@[reassoc] theorem stackRestriction_natural :
    (ordinary s i).map (stackMap.{w} hS hX hY a b φ f e).op ≫
        stackRestriction.{w} s i hS hX a =
      stackRestriction.{w} s i hS hY b ≫ MHSCat.ofHom (singularPull s i f) := by
  rw [stackRestriction, stackRestriction, ← Category.assoc,
    stackGroupoid_natural, Category.assoc, restriction_naturality, Category.assoc]

variable [Nonempty (Compactification X)] [Nonempty (Compactification Y)] [IsProper f.hom]

/-- Proper pullback on the compactified groupoid commutes with actual
stack pullback after forgetting supports. -/
@[reassoc] theorem stackForget_naturality :
    supportPull s i a b φ f e ≫ stackForget.{w} s i hS hX a =
      stackForget.{w} s i hS hY b ≫ (ordinary s i).map (stackMap.{w} hS hX hY a b φ f e).op := by
  apply (cancel_mono (stackGroupoid.{w} s i hS hX a).hom).mp
  rw [stackForget, stackForget, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, stackGroupoid_natural, Category.assoc, Iso.inv_hom_id_assoc,
    forgetCompact_naturality]

/-- Pullback of interior classes along a proper equivariant map. -/
def stackInteriorPull :
    MHSCat.of (stackInterior.{w} s i hS hY b) ⟶ MHSCat.of (stackInterior.{w} s i hS hX a) :=
  MHSCat.rangeMap (supportPull s i a b φ f e)
    ((ordinary s i).map (stackMap.{w} hS hX hY a b φ f e).op)
    (stackForget_naturality.{w} s i hS hX hY a b φ f e)

@[reassoc] theorem stackInteriorPull_restriction :
    stackInteriorPull.{w} s i hS hX hY a b φ f e ≫ interiorRestriction.{w} s i hS hX a =
      interiorRestriction.{w} s i hS hY b ≫ MHSCat.ofHom (singularPull s i f) := by
  rw [interiorRestriction, interiorRestriction, stackInteriorPull, ← Category.assoc,
    MHSCat.rangeMap_ι, Category.assoc, stackRestriction_natural, Category.assoc]

end StackMHS.FiniteAction
