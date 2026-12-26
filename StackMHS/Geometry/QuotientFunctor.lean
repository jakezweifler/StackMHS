module

public import StackMHS.Descent.QuotientExtension
public import StackMHS.Geometry.StackQuotient

/-!
# Functoriality of quotients after transport to the small models

Transport the 2-isomorphisms of the quotient construction across
the equivalences with the hom-shrunk models. Pass to the classes
of the maps in the category of SFT stacks.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Stack AlgebraicGeometry.Space

namespace StackMHS.Descent.StackQuotient

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}

section Models
open Stacks.Groupoids GroupoidPresentation
open AlgebraicGeometry.GroupoidScheme.Hom (comp)
universe w

variable {X Y T : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}

def unit (P : GroupoidPresentation B S hS X.val) :
    BasedFunctor.id (quotientStack P.groupoid) ≅
      BasedFunctor.comp P.basedFunctor (inverseBasedFunctor P) :=
  BasedNatIso.mkNatIso P.equivalence.unitIso P.equivalence.isHomLift_unitIso_hom_app

def counit (P : GroupoidPresentation B S hS X.val) :
    BasedFunctor.comp (inverseBasedFunctor P) P.basedFunctor ≅ BasedFunctor.id X.val :=
  BasedNatIso.mkNatIso P.equivalence.counitIso P.equivalence.isHomLift_counitIso_hom_app

variable (hS : B.Contains S) {A D E : GroupoidScheme S}
    (hU : B.Contains A.objects.left) (hR : B.Contains A.arrows.left)
    (hV : B.Contains D.objects.left) (hJ : B.Contains D.arrows.left)
    (hW : B.Contains E.objects.left) (hL : B.Contains E.arrows.left)
    [Smooth A.source.left] [Smooth D.source.left] [Smooth E.source.left]

local notation "hP" => B.contains_pullback_left A.source A.target hR hR
local notation "hQ" => B.contains_pullback_left D.source D.target hJ hJ
local notation "hT" => B.contains_pullback_left E.source E.target hL hL

/-- The quotient map of the identity is 2-isomorphic to the identity. -/
def mapIdIso : map.{w} hS hU hR hU hR (AlgebraicGeometry.GroupoidScheme.Hom.id A) ≅
    𝟙 (stack.{w} hS hU hR).val := by
  let f := GroupoidScheme.realizationHom (AlgebraicGeometry.GroupoidScheme.Hom.id A)
    B hS hU hR hP hU hR hP
  have ho : f.toGroupoidHom.mapObjects = 𝟙 _ :=
    yoneda.map_id (schemeSiteObject B hS hU)
  have ha : f.toGroupoidHom.mapArrows = 𝟙 _ :=
    yoneda.map_id (schemeSiteObject B hS hR)
  let P := presentation.{w} hS hU hR
  let e := left (inverseBasedFunctor P) (right (idIso f ho ha) P.basedFunctor) ≪≫ counit P
  exact Bicategory.InducedBicategory.isoMk e

set_option maxHeartbeats 650000 in
/-- The quotient of a composite is 2-isomorphic to the composite of quotient maps. -/
def mapCompIso (a : GroupoidScheme.Hom A D) (b : GroupoidScheme.Hom D E) :
    map.{w} hS hU hR hW hL (comp a b) ≅
      map.{w} hS hU hR hV hJ a ≫ map.{w} hS hV hJ hW hL b := by
  let f := GroupoidScheme.realizationHom a B hS hU hR hP hV hJ hQ
  let g := GroupoidScheme.realizationHom b B hS hV hJ hQ hW hL hT
  let h := GroupoidScheme.realizationHom (comp a b) B hS hU hR hP hW hL hT
  have ho : h.toGroupoidHom.mapObjects = f.toGroupoidHom.mapObjects ≫
      g.toGroupoidHom.mapObjects :=
    (congrArg yoneda.map (schemeSiteMap_comp B hS hU hV hW a.mapObjects b.mapObjects)).trans
      (yoneda.map_comp _ _)
  have ha : h.toGroupoidHom.mapArrows = f.toGroupoidHom.mapArrows ≫
      g.toGroupoidHom.mapArrows :=
    (congrArg yoneda.map (schemeSiteMap_comp B hS hR hJ hL a.mapArrows b.mapArrows)).trans
      (yoneda.map_comp _ _)
  let P := presentation.{w} hS hU hR
  let Q := presentation.{w} hS hV hJ
  let R := presentation.{w} hS hW hL
  let e := left (inverseBasedFunctor P) (right (compIso f g h ho ha) R.basedFunctor)
  let u := quotientStackMap f
  let v := quotientStackMap g
  let d := left (BasedFunctor.comp (inverseBasedFunctor P) u)
    (right (unit Q) (BasedFunctor.comp v R.basedFunctor))
  exact Bicategory.InducedBicategory.isoMk (e ≪≫ d)

end Models

end StackMHS.Descent.StackQuotient

namespace StackMHS.SFTStack

open Descent.StackQuotient Stacks.Groupoids
universe w

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} (hS : B.Contains S)
    {A D E : GroupoidScheme S}
    (hU : B.Contains A.objects.left) (hR : B.Contains A.arrows.left)
    (hV : B.Contains D.objects.left) (hJ : B.Contains D.arrows.left)
    (hW : B.Contains E.objects.left) (hL : B.Contains E.arrows.left)
    [Smooth A.source.left] [Smooth D.source.left] [Smooth E.source.left]
    [IsSFT A.objects.hom] [IsSFT A.arrows.hom]
    [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom]

theorem quotientMap_id :
    quotientMap.{w} hS hU hR hU hR (AlgebraicGeometry.GroupoidScheme.Hom.id A) =
      𝟙 (quotient.{w} hS hU hR) :=
  (ofMap_eq_iff (X := quotient.{w} hS hU hR) (Y := quotient.{w} hS hU hR)).2
    ⟨mapIdIso.{w} hS hU hR⟩

theorem quotientMap_comp (a : GroupoidScheme.Hom A D) (b : GroupoidScheme.Hom D E) :
    quotientMap.{w} hS hU hR hW hL (AlgebraicGeometry.GroupoidScheme.Hom.comp a b) =
      quotientMap.{w} hS hU hR hV hJ a ≫ quotientMap.{w} hS hV hJ hW hL b :=
  (ofMap_eq_iff (X := quotient.{w} hS hU hR) (Y := quotient.{w} hS hW hL)).2
    ⟨mapCompIso.{w} hS hU hR hV hJ hW hL a b⟩

end StackMHS.SFTStack
