module

public import StackMHS.Descent.QuotientPointwise
public import StackMHS.Descent.StackMap

/-!
# The 2-cell of the quotient morphism on chart points

For a map of smooth groupoid schemes, compare its postcomposition
on chart points with the action of the Stacks quotient morphism.
Combine the pointwise compatibility of 046Q with the unit of the
equivalence over the site giving the small model.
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

variable {B : BigFppfSite.{0}} {S : Scheme.{0}}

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
local notation "Φ" => BasedFunctor.toFunctor
  (quotientPointwiseMap φ)

variable {T W : Over S} (hT : B.Contains T.left) (hW : B.Contains W.left)
    {u : T ⟶ G.objects} {v : T ⟶ H.objects} {u' : W ⟶ G.objects} {v' : W ⟶ H.objects}

local notation "𝕋" => schemeSiteObject B hS hT

attribute [local implicit_reducible] embedding pt map BasedFunctor.comp
  GroupoidInAlgebraicSpaces.changeBase GroupoidInAlgebraicSpaces.toGroupoidInFunctors

abbrev onCharts : chart (presentation.{w} hS hU hR) ⥤ᵇ chart (presentation.{w} hS hV hA) :=
  quotientPointwiseMap (G := space hS hU hR) (H := space hS hV hA) φ

abbrev onQuotients : quotientStack (presentation.{w} hS hU hR).groupoid ⥤ᵇ quotientStack (presentation.{w} hS hV hA).groupoid :=
  quotientStackMap (G := space hS hU hR) (H := space hS hV hA) φ

def compatibility :
    BasedFunctor.comp (onCharts.{w} hS hU hR hV hA a)
      (pointwiseToQuotientStackBased (presentation.{w} hS hV hA).groupoid) ≅
    BasedFunctor.comp (pointwiseToQuotientStackBased (presentation.{w} hS hU hR).groupoid)
      (onQuotients.{w} hS hU hR hV hA a) :=
  quotientStackMap_commutes (G := space hS hU hR) (H := space hS hV hA) φ

/-- The compatibility of the quotient 1-morphism with the pointwise presentation. -/
def comparison :
    embedding (presentation.{w} hS hU hR) ⋙ (map.{w} hS hU hR hV hA a).hom.toFunctor ≅
      (onCharts.{w} hS hU hR hV hA a).toFunctor ⋙ embedding (presentation.{w} hS hV hA) :=
  Functor.isoWhiskerLeft (pointwiseToQuotientStack (presentation.{w} hS hU hR).groupoid)
    (Functor.isoWhiskerRight (presentation.{w} hS hU hR).equivalence.unitIso.symm
      ((onQuotients.{w} hS hU hR hV hA a).toFunctor ⋙ (presentation.{w} hS hV hA).basedFunctor.toFunctor)) ≪≫
    Functor.isoWhiskerRight
      ((BasedNatTrans.forgetful _ _).mapIso (compatibility.{w} hS hU hR hV hA a).symm)
      (presentation.{w} hS hV hA).basedFunctor.toFunctor

theorem comparison_over (x : (chart (presentation.{w} hS hU hR)).obj) :
    (stack.{w} hS hV hA).val.val.p.IsHomLift
      (𝟙 ((chart (presentation.{w} hS hU hR)).p.obj x))
      ((comparison.{w} hS hU hR hV hA a).hom.app x) := by
  let z := (pointwiseToQuotientStackBased (presentation.{w} hS hU hR).groupoid).obj x
  have h₁ : (quotientStack (presentation.{w} hS hU hR).groupoid).p.IsHomLift
      (𝟙 ((chart (presentation.{w} hS hU hR)).p.obj x))
      ((presentation.{w} hS hU hR).equivalence.unitIso.inv.app z) := by
    have h := (presentation.{w} hS hU hR).equivalence.isHomLift_unitIso_inv_app
      ((pointwiseToQuotientStackBased (presentation.{w} hS hU hR).groupoid).obj x)
    rwa [BasedFunctor.w_obj (pointwiseToQuotientStackBased (presentation.{w} hS hU hR).groupoid) x] at h
  have h₂ : (stack.{w} hS hV hA).val.val.p.IsHomLift
      (𝟙 ((chart (presentation.{w} hS hU hR)).p.obj x))
      ((presentation.{w} hS hV hA).basedFunctor.toFunctor.map
        ((onQuotients.{w} hS hU hR hV hA a).toFunctor.map
          ((presentation.{w} hS hU hR).equivalence.unitIso.inv.app z))) :=
    Functor.isHomLift_map_of_comp_eq
      (BasedFunctor.comp (onQuotients.{w} hS hU hR hV hA a) (presentation.{w} hS hV hA).basedFunctor).w _ _
  have h₃ : (quotientStack (presentation.{w} hS hV hA).groupoid).p.IsHomLift
      (𝟙 ((chart (presentation.{w} hS hU hR)).p.obj x))
      ((compatibility.{w} hS hU hR hV hA a).inv.toNatTrans.app x) :=
    (compatibility.{w} hS hU hR hV hA a).inv.isHomLift' x
  have h₄ : (stack.{w} hS hV hA).val.val.p.IsHomLift
      (𝟙 ((chart (presentation.{w} hS hU hR)).p.obj x))
      ((presentation.{w} hS hV hA).basedFunctor.toFunctor.map
        ((compatibility.{w} hS hU hR hV hA a).inv.toNatTrans.app x)) :=
    Functor.isHomLift_map_of_comp_eq (presentation.{w} hS hV hA).basedFunctor.w _ _
  change (stack.{w} hS hV hA).val.val.p.IsHomLift (𝟙 ((chart (presentation.{w} hS hU hR)).p.obj x))
    ((presentation.{w} hS hV hA).basedFunctor.toFunctor.map
    ((onQuotients.{w} hS hU hR hV hA a).toFunctor.map
          ((presentation.{w} hS hU hR).equivalence.unitIso.inv.app z)) ≫
    (presentation.{w} hS hV hA).basedFunctor.toFunctor.map
        ((compatibility.{w} hS hU hR hV hA a).inv.toNatTrans.app x))
  infer_instance

/-- The comparison at a specific point with prescribed representatives. -/
def atPoint (h : v = u ≫ a.mapObjects) :
    (map.{w} hS hU hR hV hA a).hom.obj
        (pt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u) ≅
      pt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hT v :=
  (comparison.{w} hS hU hR hV hA a).app
      (sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u) ≪≫
    (embedding (presentation.{w} hS hV hA)).mapIso (eqToIso (point_eq.{w} hS hU hR hV hA a hT h))

theorem atPoint_over (h : v = u ≫ a.mapObjects) :
    (stack.{w} hS hV hA).val.val.p.IsHomLift (𝟙 𝕋)
      (atPoint.{w} hS hU hR hV hA a hT h).hom := by
  have := comparison_over.{w} hS hU hR hV hA a
    (sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u)
  erw [atPoint, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, eqToHom_map,
    IsHomLift.eqToHom_comp_lift_iff]
  exact this

private theorem paste {A C X Y : Type*} [iA : Category* A] [iC : Category* C] [Category* X] [Category* Y]
    {p : A ⥤ X} {q : C ⥤ Y} {L : A ⥤ C} {F : X ⥤ Y}
    (i : p ⋙ F ≅ L ⋙ q) {x y : A} {s t : C} (f : x ⟶ y) (g : s ⟶ t)
    (m : p.obj x ⟶ p.obj y) (n : q.obj s ⟶ q.obj t)
    (hm : p.map f = m) (hn : q.map g = n)
    (h : L.obj x = s) (k : L.obj y = t)
    (e : L.map f ≫ eqToHom k = eqToHom h ≫ g) :
    (i.app x ≪≫ q.mapIso (eqToIso h)).hom ≫ n =
      F.map m ≫ (i.app y ≪≫ q.mapIso (eqToIso k)).hom := by
  subst s t m n
  simp only [eqToIso_refl, Functor.mapIso_refl, Iso.trans_hom, Iso.refl_hom, Iso.app_hom]
  erw [Category.comp_id, Category.comp_id]
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at e
  subst g
  exact (i.hom.naturality f).symm


section

variable {Z : AlgebraicSpaces B S hS} {I J : GroupoidInAlgebraicSpaces B S hS Z}
    (f : GroupoidInAlgebraicSpaces.Hom I J)

local notation "C" => presheafOfGroupoids (evaluationGroupoidFunctor I.toGroupoidInFunctors)
local notation "L" => presheafOfGroupoids (evaluationGroupoidFunctor J.toGroupoidInFunctors)

private theorem paste_chart {X Y : Type*} [Category* X] [Category* Y]
    {p : (C).obj ⥤ X} {q : (L).obj ⥤ Y} {F : X ⥤ Y}
    (i : p ⋙ F ≅ (quotientPointwiseMap f).toFunctor ⋙ q)
    {x y : (C).obj} {s t : (L).obj} (l : x ⟶ y) (g : s ⟶ t)
    (m : p.obj x ⟶ p.obj y) (n : q.obj s ⟶ q.obj t)
    (hm : p.map l = m) (hn : q.map g = n)
    (h : (quotientPointwiseMap f).obj x = s) (k : (quotientPointwiseMap f).obj y = t)
    (hb : HEq l.base g.base)
    (ha : HEq (f.toGroupoidHom.mapArrows.app (op x.base)
      (I.toGroupoidInFunctors.evaluationArrowEquiv (op x.base) _ _ l.fiber).val)
      (J.toGroupoidInFunctors.evaluationArrowEquiv (op s.base) _ _ g.fiber).val) :
    (i.app x ≪≫ q.mapIso (eqToIso h)).hom ≫ n =
      F.map m ≫ (i.app y ≪≫ q.mapIso (eqToIso k)).hom :=
  paste i l g m n hm hn h k (pointwise_naturality f l h k g hb ha)

end

set_option maxHeartbeats 320000 in
theorem atPoint_naturality (h : v = u ≫ a.mapObjects) (k : v' = u' ≫ a.mapObjects)
    (m : pt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u ⟶
      pt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hW u')
    (n : pt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hT v ⟶
      pt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hW v')
    (hb : base (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m =
      base (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n)
    (ha : arrow (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n =
      arrow (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m ≫ a.mapArrows) :
    (atPoint.{w} hS hU hR hV hA a hT h).hom ≫ n =
      (map.{w} hS hU hR hV hA a).hom.map m ≫
        (atPoint.{w} hS hU hR hV hA a hW k).hom := by
  have hb' : (sectionHom (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m).base =
      (sectionHom (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n).base :=
    (siteToOver B hS).map_injective hb
  have ha' : (φ).toGroupoidHom.mapArrows.app (op 𝕋)
      (value (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m) =
      value (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n := by
    apply (arrows (schemes.{w} hS hV hA) hT).injective
    exact (yonedaSchemePointEquiv_map B hS hR hA a.mapArrows (op 𝕋)
      (value (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m)).trans ha.symm
  exact paste_chart hS φ
    (p := embedding (presentation.{w} hS hU hR)) (q := embedding (presentation.{w} hS hV hA))
    (F := (map.{w} hS hU hR hV hA a).hom.toFunctor)
    (x := sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT u)
    (y := sectionPt (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hW u')
    (s := sectionPt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hT v)
    (t := sectionPt (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hW v')
    (comparison.{w} hS hU hR hV hA a)
    (sectionHom (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) m)
    (sectionHom (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) n) m n
    ((fullyFaithful (presentation.{w} hS hU hR)).map_preimage m)
    ((fullyFaithful (presentation.{w} hS hV hA)).map_preimage n)
    (point_eq.{w} hS hU hR hV hA a hT h)
    (point_eq.{w} hS hU hR hV hA a hW k)
    (heq_of_eq hb') (heq_of_eq ha')

theorem postcompose {T X Y : Over S} {x u : T ⟶ X} {v : T ⟶ Y} {g : X ⟶ Y}
    (hu : u = x ≫ 𝟙 X) (hv : v = x ≫ g ≫ 𝟙 Y) : v = u ≫ g := by
  rw [Category.comp_id] at hu hv
  rw [hu, hv]

open AlgebraicGeometry.GroupoidScheme.Hom (comp)

/-- The original groupoid, with the tautological map to the source
presentation and the given map to the target presentation, represents
the induced map between the actual fppf quotient stacks. -/
def square : MapSquare (map.{w} hS hU hR hV hA a).hom
    (presentation.{w} hS hU hR) (schemes.{w} hS hU hR)
    (presentation.{w} hS hV hA) (schemes.{w} hS hV hA)
    (toModel.{w} hS hU hR) (comp a (toModel.{w} hS hV hA)) where
  app hT x _ _ hu hv := atPoint.{w} hS hU hR hV hA a hT
    (postcompose (x := x) (g := a.mapObjects) hu hv)
  isOver hT x _ _ hu hv := atPoint_over.{w} hS hU hR hV hA a hT
    (postcompose (x := x) (g := a.mapObjects) hu hv)
  restriction := by
    intro T W hT hW g x y u v u' v' hu hv hu' hv' _ h k
    have d := postcompose (x := x) (g := a.mapObjects) (u := u) (v := v) hu hv
    have d' := postcompose (x := y) (g := a.mapObjects) (u := u') (v := v') hu' hv'
    refine atPoint_naturality.{w} hS hU hR hV hA a hT hW d d'
      (res (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT hW g h)
      (res (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hT hW g k) ?_ ?_
    · rw [res_base, res_base]
    · rw [res_arrow, res_arrow]
      change v ≫ (recovered.{w} hS hV hA).identity =
        (u ≫ (recovered.{w} hS hU hR).identity) ≫ a.mapArrows
      rw [identity_eq, identity_eq, d, Category.assoc, a.map_identity, Category.assoc]
  vertical := by
    intro T hT x y r u u' v v' hu hv hu' hv' _ _ m n hm hn ms mt ns nt
    have d := postcompose (x := x) (g := a.mapObjects) (u := u) (v := v) hu hv
    have d' := postcompose (x := y) (g := a.mapObjects) (u := u') (v := v') hu' hv'
    refine atPoint_naturality.{w} hS hU hR hV hA a hT hT d d'
      (vert (presentation.{w} hS hU hR) (schemes.{w} hS hU hR) hT m ms mt)
      (vert (presentation.{w} hS hV hA) (schemes.{w} hS hV hA) hT n ns nt) ?_ ?_
    · rw [vert_base, vert_base]
    · rw [vert_arrow, vert_arrow]
      exact postcompose (x := r) (g := a.mapArrows) hm hn

variable [IsAffine S] [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- The localized map of any quotient morphism is the original map
of groupoid schemes, up to the two canonical model comparisons. -/
theorem modelMap_naturality :
    (modelIso.{w} hS hU hR).hom ≫
      AtlasSpace.modelMap (model.{w} hS hU hR).presentation (model.{w} hS hU hR).schemes
        (model.{w} hS hV hA).presentation (model.{w} hS hV hA).schemes
        (map.{w} hS hU hR hV hA a) (stack.{w} hS hV hA).property =
      (Presentation.project S).map (show Presentation.of G ⟶ Presentation.of H from a) ≫
        (modelIso.{w} hS hV hA).hom := by
  have h := AtlasSpace.modelMap_spec
    (model.{w} hS hU hR).presentation (model.{w} hS hU hR).schemes
    (model.{w} hS hV hA).presentation (model.{w} hS hV hA).schemes
    (map.{w} hS hU hR hV hA a) (stack.{w} hS hV hA).property
    (K := Presentation.of G) hU hR (presentationIso.{w} hS hU hR).hom
    ((show Presentation.of G ⟶ Presentation.of H from a) ≫ (presentationIso.{w} hS hV hA).hom)
    (square.{w} hS hU hR hV hA a)
  rw [Functor.map_comp] at h
  exact h

end StackMHS.Descent.StackQuotient
