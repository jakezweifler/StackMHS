module

public import StackMHS.Descent.GroupoidArrowLift
public import StackMHS.Descent.PresheafArrowLift
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealizationEquivalence
public import StacksFrontier.AlgebraicGeometry.Spaces.SitePullbackContainment

/-!
# Recovering full faithfulness from an equivalence of quotient stacks

Apply Stacks 046T to the morphism of the realizations over the big fppf
site. Its Cartesian condition on arrows gives uniqueness and existence
of lifts on the site. The two universal arrows of the restriction extend
this statement to arbitrary test schemes, even outside the cutoff.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.Space Stacks.Groupoids.GroupoidScheme
open StackMHS.Descent.Groupoid

universe u

namespace StackMHS.Descent.StackEquivalence

variable {S : Scheme.{u}} {G H : GroupoidScheme S} (f : GroupoidScheme.Hom G H)
    (B : BigFppfSite.{u}) (hS : B.Contains S)
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hV : B.Contains H.objects.left) (hA : B.Contains H.arrows.left)

local notation "hP" => B.contains_pullback_left G.source G.target hR hR
local notation "hQ" => B.contains_pullback_left H.source H.target hA hA
local notation "F" => realizationHom f B hS hU hR hP hV hA hQ

/-- The actual morphism of quotient stacks of the two realizations
is an equivalence over the big fppf site. -/
abbrev IsEquivalence : Prop :=
  Nonempty (Functor.IsEquivalenceOver
    (AlgebraicGeometry.Stack.quotientStack (G.realization B hS hU hR hP)).p
    (AlgebraicGeometry.Stack.quotientStack (H.realization B hS hV hA hQ)).p
    (AlgebraicGeometry.Stack.quotientStackMap F).toFunctor)

variable (he : IsEquivalence f B hS hU hR hV hA)
include he in
/-- Arrow lifting on the big site. -/
theorem uniqueLiftAt_site (W : BigFppfOver B S hS) :
    UniqueLiftAt f ((siteToOver B hS).obj W) := by
  have hp := ((AlgebraicGeometry.Stack.quotientStackMap_isEquivalenceOver_iff F).mp he).1
  let eU := yonedaSchemePointEquiv B hS hU (op W)
  let eR := yonedaSchemePointEquiv B hS hR (op W)
  let eV := yonedaSchemePointEquiv B hS hV (op W)
  let eA := yonedaSchemePointEquiv B hS hA (op W)
  have src := yonedaSchemePointEquiv_realization_source G B hS hU hR hP (op W)
  have tgt := yonedaSchemePointEquiv_realization_target G B hS hU hR hP (op W)
  have src' := yonedaSchemePointEquiv_realization_source H B hS hV hA hQ (op W)
  have tgt' := yonedaSchemePointEquiv_realization_target H B hS hV hA hQ (op W)
  have obj := yonedaSchemePointEquiv_realizationHom_mapObjects f B hS hU hR hP hV hA hQ (op W)
  have arr := yonedaSchemePointEquiv_realizationHom_mapArrows f B hS hU hR hP hV hA hQ (op W)
  exact arrow_lift_equiv
    (d := (· ≫ G.source)) (c := (· ≫ G.target))
    (d' := (· ≫ H.source)) (c' := (· ≫ H.target))
    (r' := (· ≫ f.mapArrows)) (o' := (· ≫ f.mapObjects))
    (presheaf_arrow_lift hp W) eU eR eV eA src tgt src' tgt' arr obj

include he in
/-- Lift arrows on every test scheme. -/
theorem uniqueLiftAt (T : Over S) : UniqueLiftAt f T := by
  have h (W : Over S) (hW : B.Contains W.left) : UniqueLiftAt f W :=
    uniqueLiftAt_site f B hS hU hR hV hA he (schemeSiteObject B hS hW)
  apply uniqueLiftAt_of_two f (h _ hR) _ T
  exact h _ (B.contains_pullback_left _ _ (B.contains_pullback_left f.mapObjects H.target hU hA)
    (B.contains_pullback_left H.source f.mapObjects hA hU))

include he in
/-- Every evaluation functor is fully faithful. -/
def fullyFaithful (T : Over S) : (f.evaluation T).FullyFaithful :=
  fullyFaithful_of_uniqueLiftAt f T (uniqueLiftAt f B hS hU hR hV hA he T)

end StackMHS.Descent.StackEquivalence
