module

public import StackMHS.Descent.QuotientRealization
public import StacksFrontier.AlgebraicGeometry.Stacks.InertiaQuotientStackComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.FunctorialityQuotientStackCell

/-!
# The pointwise action of a quotient map

Before stackification the Stacks 046Q map acts on chart points
and arrows by postcomposition with the two scheme morphisms.
Track the transports between the chosen representatives of points.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.Stack AlgebraicGeometry.Space
open scoped StackMHS.Descent.StackPresentation

attribute [local implicit_reducible] Bicategory.InducedBicategory
  Functor.toPseudofunctor' pseudofunctorOfIsLocallyDiscrete Quiver.Hom.toLoc
  BasedCategory.ofFunctor Grpd.forgetToCat Grpd.of

universe w

namespace StackMHS.Descent.StackQuotient

open AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}

section
variable {Z : AlgebraicSpaces B S hS} {G H : GroupoidInAlgebraicSpaces B S hS Z}
    (f : GroupoidInAlgebraicSpaces.Hom G H)

local notation "X" => presheafOfGroupoids (evaluationGroupoidFunctor G.toGroupoidInFunctors)
local notation "Y" => presheafOfGroupoids (evaluationGroupoidFunctor H.toGroupoidInFunctors)
local notation "F" => BasedFunctor.toFunctor (quotientPointwiseMap f)

/-- Equality on the base and on the arrow section determines the
square. The heterogeneous equalities account for the endpoints before
the transport by `hx` and `hy`. -/
theorem pointwise_naturality {x y : (X).obj} (m : x ⟶ y)
    {u v : (Y).obj}
    (hx : (F).obj x = u) (hy : (F).obj y = v)
    (n : u ⟶ v)
    (hb : HEq m.base n.base)
    (ha : HEq (f.toGroupoidHom.mapArrows.app (op x.base)
      (G.toGroupoidInFunctors.evaluationArrowEquiv (op x.base) _ _ m.fiber).val)
      (H.toGroupoidInFunctors.evaluationArrowEquiv (op u.base) _ _ n.fiber).val) :
    (F).map m ≫ eqToHom hy = eqToHom hx ≫ n := by
  subst u v
  exact (Category.comp_id ((F).map m)).trans
    ((pointwiseHom_ext H.toGroupoidInFunctors (f := (F).map m) (g := n)
      (eq_of_heq hb) ((quotientPointwiseMap_arrow f m).trans (eq_of_heq ha))).trans
      (Category.id_comp n).symm)

end

attribute [local implicit_reducible] schemes presentation
  GroupoidInAlgebraicSpaces.SchemePresentation.derealization
  GroupoidInAlgebraicSpaces.SchemePresentation.groupoidObject
  GroupoidScheme.ofGroupoidObject Deformation.GroupoidObject.ofUniversal

variable (hS : B.Contains S) {G H : GroupoidScheme S}
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hV : B.Contains H.objects.left) (hA : B.Contains H.arrows.left)
    [Smooth G.source.left] [Smooth H.source.left] (a : GroupoidScheme.Hom G H)

local notation "hP" => B.contains_pullback_left G.source G.target hR hR
local notation "hQ" => B.contains_pullback_left H.source H.target hA hA
local notation "φ" => GroupoidScheme.realizationHom a B hS hU hR hP hV hA hQ
local notation "Φ" => BasedFunctor.toFunctor (quotientPointwiseMap φ)

variable {T W : Over S} (hT : B.Contains T.left) (hW : B.Contains W.left)
    {u : T ⟶ G.objects} {v : T ⟶ H.objects} {u' : W ⟶ G.objects} {v' : W ⟶ H.objects}

local notation "𝕋" => schemeSiteObject B hS hT

theorem fiber_eq (h : v = u ≫ a.mapObjects) :
    ((Φ).obj (sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u)).fiber =
      (objects (schemes.{w} hS hV hA) hT).symm v := by
  refine (quotientPointwiseMap_obj_fiber φ
    (sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u)).trans ?_
  apply (objects (schemes.{w} hS hV hA) hT).injective
  refine (yonedaSchemePointEquiv_map B hS hU hV a.mapObjects (op 𝕋)
    ((objects (schemes.{w} hS hU hR) hT).symm u)).trans ?_
  exact (congrArg (· ≫ a.mapObjects)
    (Equiv.apply_symm_apply (objects (schemes.{w} hS hU hR) hT) u)).trans
    (h.symm.trans (Equiv.apply_symm_apply _ _).symm)

theorem point_eq (h : v = u ≫ a.mapObjects) :
    (Φ).obj (sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u) =
      sectionPt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hT v :=
  congrArg (fun z => (⟨𝕋, z⟩ : (chart (presentation.{w} hS hV hA)).obj))
    (fiber_eq.{w} hS hU hR hV hA a hT h)

theorem point_naturality (h : v = u ≫ a.mapObjects) (k : v' = u' ≫ a.mapObjects)
    (m : pt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u ⟶
      pt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hW u')
    (n : pt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hT v ⟶
      pt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hW v')
    (hb : base (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m =
      base (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n)
    (ha : arrow (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n =
      arrow (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m ≫ a.mapArrows) :
    (Φ).map (sectionHom (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m) ≫
      eqToHom (point_eq.{w} hS hU hR hV hA a hW k) =
      eqToHom (point_eq.{w} hS hU hR hV hA a hT h) ≫
        sectionHom (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n := by
  have hb' : (sectionHom (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m).base =
      (sectionHom (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n).base :=
    (siteToOver B hS).map_injective hb
  have ha' : (φ).toGroupoidHom.mapArrows.app (op 𝕋)
      (value (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m) =
      value (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n := by
    apply (arrows (schemes.{w} hS hV hA) hT).injective
    exact (yonedaSchemePointEquiv_map B hS hR hA a.mapArrows (op 𝕋)
      (value (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m)).trans ha.symm
  have hn := pointwise_naturality φ
    (x := sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u)
    (y := sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hW u')
    (u := sectionPt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hT v)
    (v := sectionPt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hW v')
    (sectionHom (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m)
    (point_eq.{w} hS hU hR hV hA a hT h) (point_eq.{w} hS hU hR hV hA a hW k)
    (sectionHom (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n)
    (heq_of_eq hb') (heq_of_eq ha')
  exact hn

end StackMHS.Descent.StackQuotient
