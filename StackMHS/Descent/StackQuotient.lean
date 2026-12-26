module

public import StackMHS.Geometry.StackModel
public import StacksFrontier.AlgebraicGeometry.Groupoids.Slicing.GroupoidInverse
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.SmoothQuotientStackModel
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.Functoriality

/-!
# Scheme models of quotients of smooth groupoid schemes

Use Stacks 04TK for the actual fppf quotient, with its small
hom-equivalent model in the universe of the site. The change from the
explicit terminal algebraic space to the chosen terminal object of the
site does not change the underlying quotient. A map of groupoid schemes
induces the Stacks 046Q map, transported across the small models.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.Stack AlgebraicGeometry.Space
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Descent.StackQuotient

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} (hS : B.Contains S)
    {G H : GroupoidScheme S} (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hV : B.Contains H.objects.left) (hA : B.Contains H.arrows.left)

local notation "hP" => B.contains_pullback_left G.source G.target hR hR
local notation "hQ" => B.contains_pullback_left H.source H.target hA hA

/-- Realize the groupoid in algebraic spaces on the given site. -/
abbrev space := G.realization B hS hU hR hP

theorem smooth [Smooth G.source.left] :
    GroupoidInAlgebraicSpaces.IsSmooth B S hS (space hS hU hR) := by
  have : IsIso G.inverse.left := groupoidInverse_left_isIso G
  have ht : Smooth G.target.left := by
    rw [show G.target.left = G.inverse.left ≫ G.source.left from
      congrArg Over.Hom.left G.source_inverse.symm]
    infer_instance
  exact ⟨(holdsOnEveryEtaleChart_yoneda_map_iff B S hS Smooth.isEtaleLocalOnSourceAndTarget
      (schemeSiteMap B hS hR hU G.source)).mpr (inferInstanceAs (Smooth G.source.left)),
    (holdsOnEveryEtaleChart_yoneda_map_iff B S hS Smooth.isEtaleLocalOnSourceAndTarget
      (schemeSiteMap B hS hR hU G.target)).mpr ht⟩

variable [Smooth G.source.left]

/-- The pinned Stacks quotient with its hom sets in the small universe. -/
abbrev stack : AlgebraicStacks.{0,w} B S hS :=
  smoothQuotientAlgebraicStack (smooth hS hU hR)

/-- The tautological smooth presentation by the original groupoid. -/
def presentation : GroupoidPresentation B S hS (stack.{w} hS hU hR).val.val where
  groupoid := GroupoidInAlgebraicSpaces.changeBase ((isTerminal_baseSpace B S hS).from _)
    (space hS hU hR)
  smooth := smooth hS hU hR
  equivalence := smoothQuotientAlgebraicStackEquivalenceOver.{0,w} (smooth hS hU hR)

/-- The original object and arrow schemes represent the spaces of the presentation. -/
def schemes :
    GroupoidInAlgebraicSpaces.SchemePresentation (presentation.{w} hS hU hR).groupoid :=
  ⟨G.objects, G.arrows, hU, hR, Iso.refl _, Iso.refl _⟩

/-- Scheme model for the quotient of an SFT groupoid. -/
def model [IsSFT G.objects.hom] [IsSFT G.arrows.hom] :
    SchemeModel (stack.{w} hS hU hR).val :=
  { presentation := presentation.{w} hS hU hR
    schemes := schemes.{w} hS hU hR
    objectsSFT := inferInstanceAs (IsSFT G.objects.hom)
    arrowsSFT := inferInstanceAs (IsSFT G.arrows.hom) }

variable [Smooth H.source.left]

/-- The Stacks quotient morphism, with the equivalences at its endpoints. -/
def map (a : GroupoidScheme.Hom G H) :
    (stack.{w} hS hU hR).val ⟶ (stack.{w} hS hV hA).val :=
  let P := presentation.{w} hS hU hR
  let Q := presentation.{w} hS hV hA
  let b := quotientStackMap (GroupoidScheme.realizationHom a B hS hU hR hP hV hA hQ)
  Bicategory.InducedBicategory.mkHom
    (BasedFunctor.comp (GroupoidPresentation.inverseBasedFunctor P)
      (BasedFunctor.comp b Q.basedFunctor))

end StackMHS.Descent.StackQuotient
