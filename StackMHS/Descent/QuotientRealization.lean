module

public import StackMHS.Descent.StackQuotient

/-!
# The scheme presentation of a quotient recovers the original groupoid

The two underlying schemes are definitionally the same ones.
Check compatibility with composition on the scheme of composable
pairs and use it to recover the identity by uniqueness.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids
open AlgebraicGeometry.Stack AlgebraicGeometry.Space
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Descent.StackQuotient

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} (hS : B.Contains S)
    {G : GroupoidScheme S} (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    [Smooth G.source.left]

local notation "hP" => B.contains_pullback_left G.source G.target hR hR
abbrev recovered := (schemes.{w} hS hU hR).derealization

attribute [local implicit_reducible] schemes presentation
  GroupoidInAlgebraicSpaces.SchemePresentation.derealization
  GroupoidInAlgebraicSpaces.SchemePresentation.groupoidObject
  GroupoidScheme.ofGroupoidObject Bicategory.InducedBicategory Deformation.GroupoidObject.ofUniversal

theorem source_eq : (recovered.{w} hS hU hR).source = G.source := by
  have h := (schemes.{w} hS hU hR).yoneda_source
  change yoneda.map (schemeSiteMap B hS hR hU (recovered.{w} hS hU hR).source) =
    𝟙 _ ≫ yoneda.map (schemeSiteMap B hS hR hU G.source) ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact congrArg (siteToOver B hS).map (yoneda.map_injective h)

theorem target_eq : (recovered.{w} hS hU hR).target = G.target := by
  have h := (schemes.{w} hS hU hR).yoneda_target
  change yoneda.map (schemeSiteMap B hS hR hU (recovered.{w} hS hU hR).target) =
    𝟙 _ ≫ yoneda.map (schemeSiteMap B hS hR hU G.target) ≫ 𝟙 _ at h
  rw [Category.id_comp, Category.comp_id] at h
  exact congrArg (siteToOver B hS).map (yoneda.map_injective h)

theorem compose_site {T : Over S} (hT : B.Contains T.left) (a b : T ⟶ G.arrows)
    (h : a ≫ (recovered.{w} hS hU hR).source = b ≫ (recovered.{w} hS hU hR).target) (k : a ≫ G.source = b ≫ G.target) :
    (recovered.{w} hS hU hR).compose a b h = G.compose a b k := by
  let x := (AtlasPoints.arrows (schemes.{w} hS hU hR) hT).symm a
  let y := (AtlasPoints.arrows (schemes.{w} hS hU hR) hT).symm b
  have hx : AtlasPoints.arrows (schemes.{w} hS hU hR) hT x = a := Equiv.apply_symm_apply _ _
  have hy : AtlasPoints.arrows (schemes.{w} hS hU hR) hT y = b := Equiv.apply_symm_apply _ _
  have e : (space hS hU hR).source.hom.app (op (schemeSiteObject B hS hT)) x =
      (space hS hU hR).target.hom.app (op (schemeSiteObject B hS hT)) y := by
    exact (AtlasPoints.objects (schemes.{w} hS hU hR) hT).injective
      ((AtlasPoints.source (schemes.{w} hS hU hR) hT x).symm.trans
        ((congrArg (· ≫ (recovered.{w} hS hU hR).source) hx).trans
          (h.trans ((congrArg (· ≫ (recovered.{w} hS hU hR).target) hy.symm).trans (AtlasPoints.target (schemes.{w} hS hU hR) hT y)))))
  have s := AtlasPoints.compose (schemes.{w} hS hU hR) hT x y e (by rw [hx, hy]; exact h)
  have t := GroupoidScheme.realization_compose G B hS hU hR hP (op (schemeSiteObject B hS hT))
    x y e (show AtlasPoints.arrows (schemes.{w} hS hU hR) hT x ≫ G.source =
      AtlasPoints.arrows (schemes.{w} hS hU hR) hT y ≫ G.target by rw [hx, hy]; exact k)
  exact (groupoidCompose_arrow_eq (G := (recovered.{w} hS hU hR)) _ _ _ _ h _ hx.symm hy.symm).trans
    (s.symm.trans (t.trans (groupoidCompose_arrow_eq (G := G) _ _ _ _ _ k hx hy)))

theorem compose_eq {T : Over S} (a b : T ⟶ G.arrows)
    (h : a ≫ (recovered.{w} hS hU hR).source = b ≫ (recovered.{w} hS hU hR).target) (k : a ≫ G.source = b ≫ G.target) :
    (recovered.{w} hS hU hR).compose a b h = G.compose a b k := by
  have hw : pullback.fst G.source G.target ≫ (recovered.{w} hS hU hR).source =
      pullback.snd G.source G.target ≫ (recovered.{w} hS hU hR).target := by
    rw [source_eq, target_eq]
    exact pullback.condition
  have hh := congrArg (pullback.lift a b k ≫ ·)
    (compose_site hS hU hR hP _ _ hw pullback.condition)
  rw [groupoidCompose_pre, groupoidCompose_pre] at hh
  exact (groupoidCompose_arrow_eq (G := (recovered.{w} hS hU hR)) _ _ _ _ h _ (pullback.lift_fst _ _ _).symm
    (pullback.lift_snd _ _ _).symm).trans (hh.trans
      (groupoidCompose_arrow_eq (G := G) _ _ _ _ _ k (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)))

theorem identity_eq : (recovered.{w} hS hU hR).identity = G.identity := by
  have hx : G.identity ≫ (recovered.{w} hS hU hR).source = 𝟙 G.objects := by rw [source_eq, G.source_identity]
  have hy : (recovered.{w} hS hU hR).identity ≫ G.target = 𝟙 G.objects := by
    rw [← target_eq hS hU hR]
    exact (recovered.{w} hS hU hR).target_identity
  have hl := (recovered.{w} hS hU hR).right_identity G.objects G.identity (by
    rw [Category.assoc, Category.assoc, (recovered.{w} hS hU hR).target_identity, Category.comp_id])
  have hr := G.left_identity G.objects (recovered.{w} hS hU hR).identity (by
    rw [Category.assoc, Category.assoc, G.source_identity, Category.comp_id])
  have hc := compose_eq hS hU hR G.identity (recovered.{w} hS hU hR).identity
    (hx.trans (recovered.{w} hS hU hR).target_identity.symm) (G.source_identity.trans hy.symm)
  refine hr.symm.trans ((groupoidCompose_arrow_eq (G := G) _ _ _ _ _ _ ?_ rfl).trans
    (hc.symm.trans ((groupoidCompose_arrow_eq (G := (recovered.{w} hS hU hR)) _ _ _ _ _ _ rfl ?_).trans hl)))
  · rw [← Category.assoc, hy, Category.id_comp]
  · rw [← Category.assoc, hx, Category.id_comp]

/-- The original scheme groupoid maps to the one de-realized from its presentation. -/
def toModel : GroupoidScheme.Hom G (recovered.{w} hS hU hR) where
  mapObjects := 𝟙 G.objects
  mapArrows := 𝟙 G.arrows
  map_source := by rw [Category.id_comp, source_eq, Category.comp_id]
  map_target := by rw [Category.id_comp, target_eq, Category.comp_id]
  map_identity := by rw [Category.id_comp, identity_eq, Category.comp_id]
  map_comp T a b k h := by
    have e := compose_eq hS hU hR a b
      (by rw [source_eq, target_eq, k]) k
    rw [Category.comp_id]
    exact e.symm.trans (groupoidCompose_arrow_eq (G := (recovered.{w} hS hU hR)) _ _ _ _ _ h (Category.comp_id _).symm
      (Category.comp_id _).symm)

/-- The reverse comparison. -/
def fromModel : GroupoidScheme.Hom (recovered.{w} hS hU hR) G where
  mapObjects := 𝟙 G.objects
  mapArrows := 𝟙 G.arrows
  map_source := (Category.id_comp _).trans
    ((source_eq.{w} hS hU hR).symm.trans (Category.comp_id _).symm)
  map_target := (Category.id_comp _).trans
    ((target_eq.{w} hS hU hR).symm.trans (Category.comp_id _).symm)
  map_identity := (Category.id_comp _).trans
    ((identity_eq.{w} hS hU hR).symm.trans (Category.comp_id _).symm)
  map_comp T a b h k := by
    have e := compose_eq hS hU hR a b h
      (by simpa only [source_eq, target_eq] using h)
    refine (Category.comp_id _).trans ?_
    exact e.trans (groupoidCompose_arrow_eq (G := G) _ _ _ _ _ k (Category.comp_id _).symm
      (Category.comp_id _).symm)

variable [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- De-realization gives an isomorphic presentation already before localization. -/
def presentationIso : Presentation.of G ≅ Presentation.of (model.{w} hS hU hR).schemes.derealization where
  hom := toModel.{w} hS hU hR
  inv := fromModel.{w} hS hU hR
  hom_inv_id := CartesianOver.groupoidHom_ext _ _ (Category.id_comp _) (Category.id_comp _)
  inv_hom_id := CartesianOver.groupoidHom_ext _ _ (Category.id_comp _) (Category.id_comp _)

/-- Comparison of the original groupoid with the model of its quotient stack. -/
def modelIso : (Presentation.project S).obj (Presentation.of G) ≅
    (model.{w} hS hU hR).localized :=
  (Presentation.project S).mapIso (presentationIso.{w} hS hU hR)

end StackMHS.Descent.StackQuotient
