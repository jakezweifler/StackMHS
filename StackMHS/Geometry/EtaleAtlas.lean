module

public import StackMHS.Geometry.EtaleAtlasShrink
public import StackMHS.Descent.EtaleAtlasRelation
public import StackMHS.Geometry.Proj.Projective
public import StackMHS.Hodge.DMStack

/-!
# An étale SFT scheme model of a separated finite-type DM stack

Over an affine base, both the chart and the relation can be taken
affine. The resulting groupoid is a model of the original stack, so
the comparison with the ordinary cohomology functor applies directly.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.DMStack

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S} [IsAffine S]
    (X : DMStack.{w} B S hS)

/-- A single affine étale atlas with affine scheme of arrows. Smoothness of
the stack, when given, passes to the chart. -/
theorem exists_affineEtaleModel :
    ∃ D : SchemeModel X.obj.stack,
      IsAffine D.schemes.objects.left ∧ IsAffine D.schemes.arrows.left ∧
      Etale D.schemes.derealization.source.left ∧
      (AlgebraicStacks.IsSmooth B S hS (structureMorphism B S hS X.obj.algebraicStack) →
        Smooth D.schemes.objects.hom) := by
  let Y := X.obj.algebraicStack
  obtain ⟨W, a, ha, he, hs⟩ := EtaleAtlas.exists_affine Y
    (FiniteTypeAtlas.compact Y X.property.1) X.property.2.1
  let U : Over S := Over.mk (B.inclusion.map W.hom)
  have hU : B.Contains U.left := W.left.property
  have : IsAffine U.left := ha
  have : LocallyOfFiniteType U.hom :=
    FiniteTypeAtlas.chart_lft Y X.property.1.1 a (EtaleAtlas.smooth_of_etale Y a he)
  have : IsSFT U.hom := {}
  have hΔ := Descent.AtlasRelation.affine_diagonal Y X.property.2.1 X.property.2.2
  obtain ⟨R, hR, hr, haR, ⟨e⟩⟩ :=
    Descent.AtlasRelation.exists_affine_sft Y.property hU a.hom he hΔ
  have hsur := (pointsMap_surjective_iff_isRelativelySurjective.{0,w,0} B S hS a he.1).mp hs
  exact ⟨SchemeModel.ofAtlas Y.property hU hR a.hom he.1
    (isRelativelySmooth_of_isRelativelyEtale B S hS a.hom he).2 hsur e,
    ha, haR, Descent.AtlasRelation.source_etale Y.property hU a.hom he hR hsur e,
    fun hsm => EtaleAtlas.chart_smooth Y hsm a he⟩

/-- A smooth separated finite-type DM stack has an étale scheme model
with smooth objects and quasi-projective objects and arrows. -/
theorem exists_etaleModel
    (hsm : AlgebraicStacks.IsSmooth B S hS (structureMorphism B S hS X.obj.algebraicStack)) :
    ∃ D : SchemeModel X.obj.stack,
      Smooth (objects D.schemes.derealization).π ∧
      IsQuasiProjective (objects D.schemes.derealization).π ∧
      IsQuasiProjective (arrows D.schemes.derealization).π ∧
      Etale (source D.schemes.derealization).hom := by
  obtain ⟨D, hU, hR, he, hs⟩ := exists_affineEtaleModel X
  exact ⟨D, hs hsm, IsQuasiProjective.of_affine D.schemes.objects.hom,
    IsQuasiProjective.of_affine D.schemes.arrows.hom, he⟩

end StackMHS.DMStack
