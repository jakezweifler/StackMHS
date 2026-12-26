module

public import StackMHS.Descent.StackFullyFaithful
public import StackMHS.Descent.FppfSaturation
public import StackMHS.Descent.GroupoidReach

/-!
# Equivalence of quotient stacks implies Betti equivalence

For a morphism of groupoid schemes inducing an equivalence of the
quotient stacks on the big fppf site, the saturation clause of Stacks
046T yields local lifts to the transporter. If the source groupoid has
smooth source map, the transporter is then smooth surjective. Full
faithfulness from the other clause and the Morita comparison prove
invariance in every degree for arbitrary coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.Space Stacks.Groupoids.GroupoidScheme
open StackMHS.Descent.Groupoid

namespace StackMHS.Descent.StackEquivalence

variable {S : Scheme.{0}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)
    (B : BigFppfSite.{0}) (hS : B.Contains S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hV : B.Contains H.objects.left) (hA : B.Contains H.arrows.left)

local notation "hP" => B.contains_pullback_left G.source G.target hR hR
local notation "hQ" => B.contains_pullback_left H.source H.target hA hA
local notation "F" => realizationHom f B hS hU hR hP hV hA hQ
local notation "G₁" => G.realization B hS hU hR hP
local notation "H₁" => H.realization B hS hV hA hQ
/-- The map on object spaces of the realized groupoid morphism. -/
abbrev objectMap : (G₁).objects ⟶ (H₁).objects :=
  ObjectProperty.homMk (F).toGroupoidHom.mapObjects

local notation "ι" => objectMap f B hS hU hR hV hA

/-- Convert a lift through the saturation of Stacks 046T into a lift
of the corresponding scheme map through the transporter. Invert the
arrow to match the two choices of orientation. -/
theorem lift_of_saturation {T : BigFppfOver B S hS} (g : T ⟶ schemeSiteObject B hS hV)
    (z : (AlgebraicSpaces.fiberProduct B S hS ι (H₁).target).obj.obj (op T))
    (hz : (GroupoidInAlgebraicSpaces.fiberProductSnd ι (H₁).target ≫ (H₁).source).hom.app (op T) z = g) :
    ∃ k : B.inclusion.obj T.left ⟶ (pullback f.mapObjects H.source).left,
      k ≫ (reach f).left = B.inclusion.map g.left := by
  let x := (GroupoidInAlgebraicSpaces.fiberProductFst ι (H₁).target).hom.app (op T) z
  let a := (GroupoidInAlgebraicSpaces.fiberProductSnd ι (H₁).target).hom.app (op T) z
  have hx : (F).toGroupoidHom.mapObjects.app (op T) x = (H₁).target.hom.app (op T) a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := (ι).hom) (g := (H₁).target.hom)) (op T)) z
  let u := yonedaSchemePointEquiv B hS hU (op T) x
  let p := yonedaSchemePointEquiv B hS hA (op T) a
  have ht : u ≫ f.mapObjects = p ≫ H.target :=
    (yonedaSchemePointEquiv_realizationHom_mapObjects f B hS hU hR hP hV hA hQ (op T) x).symm.trans
      ((congrArg (yonedaSchemePointEquiv B hS hV (op T)) hx).trans
        (yonedaSchemePointEquiv_realization_target H B hS hV hA hQ (op T) a).symm)
  have hs : p ≫ H.source = (siteToOver B hS).map g :=
    (yonedaSchemePointEquiv_realization_source H B hS hV hA hQ (op T) a).trans
      (congrArg (yonedaSchemePointEquiv B hS hV (op T)) hz)
  let k : (siteToOver B hS).obj T ⟶ pullback f.mapObjects H.source :=
    pullback.lift u (p ≫ H.inverse) (by rw [Category.assoc, H.source_inverse, ht])
  have hk : k ≫ reach f = (siteToOver B hS).map g := by
    rw [reach, ← Category.assoc, show k ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _,
      Category.assoc, H.target_inverse, hs]
  exact ⟨k.left, congrArg Over.Hom.left hk⟩

variable (he : IsEquivalence f B hS hU hR hV hA) [Smooth G.source.left]

include he in
/-- The geometric saturation condition follows from the equivalence of
quotient stacks and smoothness of the source map of G. -/
theorem smooth_surjective : Smooth (reach f).left ∧ Surjective (reach f).left := by
  have hσ := ((AlgebraicGeometry.Stack.quotientStackMap_isEquivalenceOver_iff F).mp he).2
  let V := schemeSiteObject B hS hV
  have hr := hσ.imageSieve_mem (U := V) (𝟙 V)
  refine smooth_surjective_of_sieve B hS (reach f).left
    (smooth_self_reach f (fullyFaithful f B hS hU hR hV hA he)) hr ?_
  rintro T g ⟨z, hz⟩
  exact lift_of_saturation f B hS hU hR hV hA g z (hz.trans (Category.comp_id g))

include he in
/-- Invariance of stabilized singular cohomology under a morphism of
smooth SFT presentations inducing an equivalence of quotient stacks. -/
theorem bijective [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom] (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ) :
    Function.Bijective (SimplicialBetti.pullB s R a (nerveMap f)) := by
  obtain ⟨_, _⟩ := smooth_surjective f B hS hU hR hV hA he
  exact bijective_of_morita f s R a (fullyFaithful f B hS hU hR hV hA he)

end StackMHS.Descent.StackEquivalence
