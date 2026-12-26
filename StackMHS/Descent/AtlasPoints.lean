module

public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealizationComparison

/-!
# Generalized points of an atlas represented by schemes

Compute the source, target and composition on points of a Stacks
scheme presentation, in the slice of schemes over the base. The
compatibility applies on all objects in the size cutoff.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces

namespace StackMHS.Descent.AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {Z : AlgebraicSpaces B S hS} {G : GroupoidInAlgebraicSpaces B S hS Z}
    (D : SchemePresentation G)

variable {T U : Over S} (hT : B.Contains T.left) (hU : B.Contains U.left)

local notation "𝕋" => schemeSiteObject B hS hT
local notation "𝕌" => schemeSiteObject B hS hU

/-- Read a section as a map of schemes. -/
def points {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type} {V : Over S} (hV : B.Contains V.left)
    (e : F ≅ yoneda.obj (schemeSiteObject B hS hV)) : F.obj (op 𝕋) ≃ (T ⟶ V) :=
  (Iso.toEquiv (e.app (op 𝕋))).trans (yonedaSchemePointEquiv B hS hV (op 𝕋))

theorem points_natural {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type} {V : Over S} (hV : B.Contains V.left)
    (e : F ≅ yoneda.obj (schemeSiteObject B hS hV))
    (g : 𝕋 ⟶ 𝕌) (x : F.obj (op 𝕌)) :
    points hT hV e (F.map g.op x) = (siteToOver B hS).map g ≫ points hU hV e x := by
  change (siteToOver B hS).map (e.hom.app (op 𝕋) (F.map g.op x)) =
    (siteToOver B hS).map g ≫ (siteToOver B hS).map (e.hom.app (op 𝕌) x)
  rw [NatTrans.naturality_apply, ← Functor.map_comp]
  rfl

theorem points_map {F F' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
    {V V' : Over S} (hV : B.Contains V.left) (hV' : B.Contains V'.left)
    (e : F ≅ yoneda.obj (schemeSiteObject B hS hV))
    (e' : F' ≅ yoneda.obj (schemeSiteObject B hS hV'))
    (α : F ⟶ F') (a : V ⟶ V')
    (ha : yoneda.map (schemeSiteMap B hS hV hV' a) = e.inv ≫ α ≫ e'.hom)
    (x : F.obj (op 𝕋)) : points hT hV' e' (α.app (op 𝕋) x) = points hT hV e x ≫ a := by
  have hw := yonedaSchemePointEquiv_map B hS hV hV' a (op 𝕋) (e.hom.app (op 𝕋) x)
  rw [ha] at hw
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, CategoryTheory.Iso.hom_inv_id_app_apply]
    at hw
  exact hw

abbrev objects : G.objects.obj.obj (op 𝕋) ≃ (T ⟶ D.derealization.objects) :=
  points hT D.containsObjects D.objectsIso

abbrev arrows : G.arrows.obj.obj (op 𝕋) ≃ (T ⟶ D.derealization.arrows) :=
  points hT D.containsArrows D.arrowsIso

theorem source (r : G.arrows.obj.obj (op 𝕋)) :
    arrows D hT r ≫ D.derealization.source = objects D hT (G.source.hom.app (op 𝕋) r) :=
  (points_map hT D.containsArrows D.containsObjects D.arrowsIso D.objectsIso G.source.hom _
    D.yoneda_source r).symm

theorem target (r : G.arrows.obj.obj (op 𝕋)) :
    arrows D hT r ≫ D.derealization.target = objects D hT (G.target.hom.app (op 𝕋) r) :=
  (points_map hT D.containsArrows D.containsObjects D.arrowsIso D.objectsIso G.target.hom _
    D.yoneda_target r).symm

theorem objects_natural (g : 𝕋 ⟶ 𝕌) (x : G.objects.obj.obj (op 𝕌)) :
    objects D hT (G.objects.obj.map g.op x) = (siteToOver B hS).map g ≫ objects D hU x :=
  points_natural hT hU D.containsObjects D.objectsIso g x

theorem arrows_natural (g : 𝕋 ⟶ 𝕌) (x : G.arrows.obj.obj (op 𝕌)) :
    arrows D hT (G.arrows.obj.map g.op x) = (siteToOver B hS).map g ≫ arrows D hU x :=
  points_natural hT hU D.containsArrows D.arrowsIso g x

theorem compose (a b : G.arrows.obj.obj (op 𝕋))
    (h : G.source.hom.app (op 𝕋) a = G.target.hom.app (op 𝕋) b)
    (w : arrows D hT a ≫ D.derealization.source = arrows D hT b ≫ D.derealization.target) :
    arrows D hT (G.toGroupoidInFunctors.compose (op 𝕋) a b h) =
      D.derealization.compose (arrows D hT a) (arrows D hT b) w := by
  have he : (yoneda.map (schemeSiteMap B hS D.containsArrows D.containsObjects D.source)).app
      (op 𝕋) (D.arrowsIso.hom.app (op 𝕋) a) =
      (yoneda.map (schemeSiteMap B hS D.containsArrows D.containsObjects D.target)).app
      (op 𝕋) (D.arrowsIso.hom.app (op 𝕋) b) := by
    rw [D.yoneda_source, D.yoneda_target]
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Iso.hom_inv_id_app_apply, h]
  exact (congrArg (yonedaSchemePointEquiv B hS D.containsArrows (op 𝕋))
    (D.arrowsIso_hom_realization_compose (op 𝕋) a b h he).symm).trans
      (Stacks.Groupoids.GroupoidScheme.realization_compose D.derealization B hS
        D.containsObjects D.containsArrows D.containsPairs (op 𝕋) _ _ he w)

end StackMHS.Descent.AtlasPoints
