/-
The comparison of the two scheme projections adapts AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/Stacks/SelfIntersectionChartQuasiFinitePair.lean,
revision ea58435651f8d008abd1b5ec5e534e75a56957bb, Apache License 2.0.
We use separatedness and retain the representing scheme of the entire
self-intersection. The pullback comparison respects the choice of legs.
-/
module

public import StackMHS.Geometry.ProperOrbit
public import StackMHS.Descent.EtaleAtlasRelation
public import StacksFrontier.AlgebraicGeometry.Stacks.SelfIntersectionChartQuasiFinitePair
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicSpaceStackMapProperties
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentingMapFunctorial
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper

/-!
# Separatedness controls both endpoints together

Apply Stacks 050H (6) to the actual atlas. Its self-intersection is
represented by the scheme of arrows, and the comparison with the
self-product over the ground field is the joint endpoint map.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.Descent.AtlasRelation

private theorem proper_schemeMap {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {R U : BigFppfOver B S hS} (e : R ⟶ U) (he : Space.IsProper B S hS (yoneda.map e)) :
    AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map e) := by
  have h := (Space.presheaf_isProper_iff B S hS (yoneda.map e)
    (isAlgebraicSpace_yoneda B S hS R) (isAlgebraicSpace_yoneda B S hS U)
    (Functor.relativelyRepresentable.map yoneda e)).mp he
  change (MorphismProperty.inverseImage
    (@AlgebraicGeometry.IsProper.{0} : MorphismProperty Scheme.{0})
    (BigFppfOver.toScheme B S hS)).relative yoneda (yoneda.map e) at h
  have hp := MorphismProperty.of_relative_map h
  exact hp

variable {K : Type} [Field K] {B : BigFppfSite.{0}} {hS : B.Contains (Sp K)}
    (X : AlgebraicStacks.{0,w} B (Sp K) hS)

local notation "base" => Over.mk (𝟙 (B.obj hS))

set_option maxHeartbeats 1500000 in
private theorem proper_pair (hsep : IsSeparatedOver B (Sp K) hS X)
    {U R : BigFppfOver B (Sp K) hS} (p : schemeStack.{0,w} B (Sp K) hS U ⟶ X)
    (e : StacksRepresentableCFG.EquivalenceOver
      (AlgebraicStacks.twoFibreProduct B (Sp K) hS p p).val.val.p
      (presheafOfCategories (yoneda.obj R ⋙ typeToCat)).p)
    (f g : R ⟶ U)
    (hf : yoneda.map f = representingMap B (Sp K) hS _ _ (yoneda.obj R) (yoneda.obj U)
      e (representedChart B (Sp K) hS U)
      (AlgebraicStacks.twoFibreProductSquare B (Sp K) hS p p).fst.hom)
    (hg : yoneda.map g = representingMap B (Sp K) hS _ _ (yoneda.obj R) (yoneda.obj U)
      e (representedChart B (Sp K) hS U)
      (AlgebraicStacks.twoFibreProductSquare B (Sp K) hS p p).snd.hom) :
    ∃ (W : Scheme.{0}) (i j : W ⟶ U.left.obj) (a : R.left.obj ⟶ W),
      IsPullback i j (B.inclusion.map U.hom) (B.inclusion.map U.hom) ∧
      AlgebraicGeometry.IsProper a ∧ a ≫ i = (BigFppfOver.toScheme B (Sp K) hS).map f ∧
      a ≫ j = (BigFppfOver.toScheme B (Sp K) hS).map g := by
  let q := structureMorphism B (Sp K) hS X
  obtain ⟨k⟩ := nonempty_equivalenceOver_twoFibreProduct_sitePullback B (Sp K) hS K hS
    (𝟙 (Sp K)) q U p
  let m := siteMap B (Sp K) hS (p ≫ q)
  let W := sitePullbackObj B (Sp K) hS m m
  let Z := AlgebraicStacks.twoFibreProduct B (Sp K) hS (p ≫ q) (p ≫ q)
  let sq := AlgebraicStacks.twoFibreProductSquare B (Sp K) hS (p ≫ q) (p ≫ q)
  let eU := representedChart B (Sp K) hS U
  let i := representingMap B (Sp K) hS Z.val (schemeStack.{0,w} B (Sp K) hS U).val
    (yoneda.obj W) (yoneda.obj U) k eU sq.fst.hom
  let j := representingMap B (Sp K) hS Z.val (schemeStack.{0,w} B (Sp K) hS U).val
    (yoneda.obj W) (yoneda.obj U) k eU sq.snd.hom
  have hs : IsPullback i j (yoneda.map m) (yoneda.map m) := by
    let _hfib : (twoFibreProductStructureFunctor B (Sp K) hS
        (schemeStack.{0,w} B (Sp K) hS U).val (schemeStack.{0,w} B (Sp K) hS U).val
        (schemeStack.{0,w} B (Sp K) hS base).val (p ≫ q).hom (p ≫ q).hom).IsFibered :=
      (CatFiberedInGroupoids.twoFibreProductSquare.{0,0,1,1}
        (p ≫ q).hom (p ≫ q).hom).pt.property.isFibered
    dsimp only [m]
    rw [← representingMap_representedChart_eq_yoneda_map_siteMap B (Sp K) hS (p ≫ q)]
    exact isPullback_representingMap_twoFibreProductSquare B (Sp K) hS
      (schemeStack.{0,w} B (Sp K) hS U).val (schemeStack.{0,w} B (Sp K) hS U).val
      (schemeStack.{0,w} B (Sp K) hS base).val
      (yoneda.obj U) (yoneda.obj U) (yoneda.obj base) eU eU
      (representedChart B (Sp K) hS base)
      (p ≫ q).hom (p ≫ q).hom (yoneda.obj W) k
  have hp : IsPullback (yoneda.preimage i) (yoneda.preimage j) m m :=
    IsPullback.of_map_of_faithful yoneda (by rwa [yoneda.map_preimage, yoneda.map_preimage])
  let c := AlgebraicStacks.mapBase B (Sp K) hS p p q
  let a := representingMap B (Sp K) hS (AlgebraicStacks.twoFibreProduct B (Sp K) hS p p).val
    Z.val (yoneda.obj R) (yoneda.obj W) e k c.hom
  have ha : Space.IsProper B (Sp K) hS a :=
    (AlgebraicStacks.isProper_iff_isProper_representingMap B (Sp K) hS
      _ _ e k c (isAlgebraicSpace_yoneda B (Sp K) hS R)
      (isAlgebraicSpace_yoneda B (Sp K) hS W)).mp
    ((AlgebraicStacks.isProper_iff_isProper_hom B (Sp K) hS c
      (AlgebraicStacks.isRepresentableByAlgebraicSpaces_of_representing B (Sp K) hS
        (yoneda.obj R) c (isAlgebraicSpace_yoneda B (Sp K) hS R) e)).mpr
      (AlgebraicStacks.isProper_mapBase_of_isSeparated B (Sp K) hS p p q hsep))
  let F := BigFppfOver.toScheme B (Sp K) hS
  have hm : F.map m = B.inclusion.map U.hom :=
    congrArg B.inclusion.map ((Category.comp_id m.left).symm.trans (Over.w m))
  refine ⟨F.obj W, F.map (yoneda.preimage i), F.map (yoneda.preimage j),
    F.map (yoneda.preimage a), ?_, proper_schemeMap (yoneda.preimage a)
    (by rwa [yoneda.map_preimage]), ?_, ?_⟩
  · rw [← hm]
    exact Functor.map_isPullback F hp
  · rw [← F.map_comp]
    apply congrArg F.map
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage, hf]
    exact (representingMap_comp B (Sp K) hS _ _ _ e k eU c.hom sq.fst.hom).symm
  · rw [← F.map_comp]
    apply congrArg F.map
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage, hg]
    exact (representingMap_comp B (Sp K) hS _ _ _ e k eU c.hom sq.snd.hom).symm

variable {U R : Over (Sp K)} [IsSFT U.hom] [IsSFT R.hom]
    (hU : B.Contains U.left) (hR : B.Contains R.left)
    (p : schemeStack.{0,w} B (Sp K) hS (Space.schemeSiteObject B hS hU) ⟶ X)
    (hf : Stack.IsRepresentableByAlgebraicSpaces B (Sp K) hS p.hom.hom)
    (hsm : HasRelativeProperty.{0,0,1,0} B (Sp K) hS
      (Space.smoothMorphismProperty B (Sp K) hS) p.hom hf)
    (hsur : HasRelativeProperty.{0,0,1,0} B (Sp K) hS
      (Space.surjectiveMorphismProperty B (Sp K) hS) p.hom hf)
    (e : SchemeModel.RepresentsRelation hU hR p.hom)

set_option maxHeartbeats 1500000 in
/-- For an atlas of a separated algebraic stack the joint map of its
scheme-valued relation is proper. No properness of the stack or
of the atlas is required. -/
theorem proper_endpoints (hsep : IsSeparatedOver B (Sp K) hS X) :
    AlgebraicGeometry.IsProper (endpoints
      (SchemeModel.ofAtlas X.property hU hR p.hom hf hsm hsur e).schemes.derealization).hom := by
  let D := (SchemeModel.ofAtlas X.property hU hR p.hom hf hsm hsur e).schemes
  let G := D.derealization
  let t := Space.schemeSiteMap B hS hR hU D.target
  let s := Space.schemeSiteMap B hS hR hU D.source
  obtain ⟨W, i, j, a, h, ha, hi, hj⟩ :=
    proper_pair X hsep p e t s
      (D.yoneda_target.trans ((Category.id_comp _).trans (Category.comp_id _)))
      (D.yoneda_source.trans ((Category.id_comp _).trans (Category.comp_id _)))
  have h' : IsPullback j i (objects G).π (objects G).π := h.flip
  let φ := h'.isoPullback
  have hφ : (endpoints G).hom = a ≫ φ.hom := by
    apply (SFT.prod_pb (objects G) (objects G)).hom_ext
    · rw [← SFT.comp_hom, endpoints, SFT.pair_fst]
      exact hj.symm.trans (congrArg (a ≫ ·) h'.isoPullback_hom_fst.symm) |>.trans
        (Category.assoc _ _ _).symm
    · rw [← SFT.comp_hom, endpoints, SFT.pair_snd]
      exact hi.symm.trans (congrArg (a ≫ ·) h'.isoPullback_hom_snd.symm) |>.trans
        (Category.assoc _ _ _).symm
  change AlgebraicGeometry.IsProper (endpoints G).hom
  rw [hφ]
  exact MorphismProperty.comp_mem (@AlgebraicGeometry.IsProper.{0} : MorphismProperty Scheme.{0})
    a φ.hom ha
    (inferInstanceAs (AlgebraicGeometry.IsProper φ.hom))

end StackMHS.Descent.AtlasRelation
