module

public import StackMHS.Geometry.ProperOrbitProjection
public import StackMHS.Geometry.ProperOrbitDiagonal

/-!
# Points of a self-intersection presentation

Equality in the topological space of stack points gives a point of the
scheme of arrows, with the indicated source and target. For the argument
on complex points the source will be étale, so that arrows out of a
rational point over ℂ are themselves rational.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Descent.AtlasRelation

variable {S : Scheme.{0}} {B : BigFppfSite.{0}} {hS : B.Contains S}
    (X : AlgebraicStacks.{0,w} B S hS)
    {U R : Over S} [IsSFT U.hom] [IsSFT R.hom]
    (hU : B.Contains U.left) (hR : B.Contains R.left)
    (p : schemeStack.{0,w} B S hS (Space.schemeSiteObject B hS hU) ⟶ X)
    (hf : Stack.IsRepresentableByAlgebraicSpaces B S hS p.hom.hom)
    (hsm : HasRelativeProperty.{0,0,1,0} B S hS
      (Space.smoothMorphismProperty B S hS) p.hom hf)
    (hsur : HasRelativeProperty.{0,0,1,0} B S hS
      (Space.surjectiveMorphismProperty B S hS) p.hom hf)
    (e : SchemeModel.RepresentsRelation hU hR p.hom)

set_option maxHeartbeats 1500000 in
/-- The given scheme of arrows sees every pair over the same stack point. -/
theorem exists_arrow_of_chartPoints_eq (x y : U.left)
    (h : chartPoints X hU p x = chartPoints X hU p y) :
    let G := (SchemeModel.ofAtlas X.property hU hR p.hom hf hsm hsur e).schemes.derealization
    ∃ r : R.left, (source G).hom r = x ∧ (target G).hom r = y := by
  let D := (SchemeModel.ofAtlas X.property hU hR p.hom hf hsm hsur e).schemes
  let V := Space.schemeSiteObject B hS hU
  let W := Space.schemeSiteObject B hS hR
  let P := twoFibreProductSquareAlgebraicStacks B S hS p p
  let _ := pointTopology B S hS (schemeFibredCategory B S hS V)
  let L := pointsHomeomorphScheme B S hS V
  obtain ⟨z, hy, hx⟩ := AlgebraicStacks.exists_point_of_isTwoFibreProduct B S hS P
    (isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS p p)
    (L.symm y) (L.symm x) h.symm
  obtain ⟨r, hr⟩ := (bijective_spacePointMap_representing B S hS (yoneda.obj W) P.pt.val e).2 z
  have leg (m : P.pt ⟶ schemeStack.{0,w} B S hS V) (g : W ⟶ V)
      (hg : yoneda.map g = representingMap B S hS P.pt.val (schemeFibredCategory B S hS V)
        (yoneda.obj W) (yoneda.obj V) e (representedChart B S hS V) m.hom) :
      (BigFppfOver.toScheme B S hS).map g (Space.pointsToScheme B S hS W r) =
        L (AlgebraicStacks.pointsMap B S hS m z) := by
    rw [← Space.pointsToScheme_pointsMap, ← pointsHomeomorphScheme_representedChartPointMap B S hS V,
      hg, ← hr]
    exact congrArg L (spacePointMap_representing_naturality B S hS (yoneda.obj W)
      (yoneda.obj V) P.pt.val (schemeFibredCategory B S hS V) e
      (representedChart B S hS V) m.hom r)
  refine ⟨Space.pointsToScheme B S hS W r, ?_, ?_⟩
  · exact (leg P.snd (Space.schemeSiteMap B hS hR hU D.source)
      (D.yoneda_source.trans ((Category.id_comp _).trans (Category.comp_id _)))).trans
      ((congrArg L hx).trans (L.apply_symm_apply _))
  · exact (leg P.fst (Space.schemeSiteMap B hS hR hU D.target)
      (D.yoneda_target.trans ((Category.id_comp _).trans (Category.comp_id _)))).trans
      ((congrArg L hy).trans (L.apply_symm_apply _))

end StackMHS.Descent.AtlasRelation
