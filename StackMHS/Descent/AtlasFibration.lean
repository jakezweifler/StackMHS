module

public import StackMHS.Descent.AtlasPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.PresentationFullyFaithful
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.ProjectionTwoArrow
public import StacksFrontier.AlgebraicGeometry.Stacks.GroupoidPresentation

/-!
# The stack map of an atlas on generalized objects and arrows

A Stacks presentation (04TI) identifies the pointwise groupoid with
a full subcategory up to equivalence in the total category. Here we
read the arrows between any two chart points as maps to the scheme
of arrows lying over a specified base morphism. We use the fully
faithful pointwise functor of Stacks 044X.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces
open AlgebraicGeometry.Stack

-- The total category is a Grothendieck construction. As in Stacks'
-- ProjectionTwoArrow, expose the definitional presentations locally.
attribute [local implicit_reducible] Bicategory.InducedBicategory
  Functor.toPseudofunctor' pseudofunctorOfIsLocallyDiscrete Quiver.Hom.toLoc
  BasedCategory.ofFunctor Grpd.forgetToCat Grpd.of

universe v w

namespace StackMHS.Descent.AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : BasedCategory.{v,w} (BigFppfOver B S hS)}
    (P : GroupoidPresentation B S hS X)
    (D : SchemePresentation P.groupoid)

abbrev chart := presheafOfGroupoids (evaluationGroupoidFunctor P.groupoid.toGroupoidInFunctors)

/-- The map of the chart to the total category. -/
def embedding : (chart P).obj ⥤ X.obj :=
  pointwiseToQuotientStack P.groupoid ⋙ P.basedFunctor.toFunctor

def fullyFaithful : (embedding P).FullyFaithful :=
  (fullyFaithfulPointwiseToQuotientStack P.groupoid).comp
    (Functor.FullyFaithful.ofFullyFaithful _)

theorem embedding_over : embedding P ⋙ X.p = (chart P).p := by
  rw [embedding, Functor.assoc, P.basedFunctor.w]
  exact (isFibredOneMorphism_pointwiseToQuotientStack P.groupoid).comp_eq

variable {T U V : Over S} {hT : B.Contains T.left} {hU : B.Contains U.left}
    {hV : B.Contains V.left}

local notation "𝕋" => schemeSiteObject B hS hT
local notation "𝕌" => schemeSiteObject B hS hU

/-- A generalized chart point as an object before stackification. -/
abbrev sectionPt (hT : B.Contains T.left) (x : T ⟶ D.derealization.objects) : (chart P).obj :=
  ⟨schemeSiteObject B hS hT, (objects D hT).symm x⟩

/-- Its image in the stack, with the specified object of the site as base. -/
def pt (hT : B.Contains T.left) (x : T ⟶ D.derealization.objects) : X.obj :=
  (embedding P).obj (sectionPt P D hT x)

theorem pt_base (hT : B.Contains T.left) (x : T ⟶ D.derealization.objects) :
    X.p.obj (pt P D hT x) = schemeSiteObject B hS hT :=
  Functor.congr_obj (embedding_over P) _

variable {x : T ⟶ D.derealization.objects} {y : U ⟶ D.derealization.objects}
    {z : V ⟶ D.derealization.objects}

def sectionHom (m : pt P D hT x ⟶ pt P D hU y) :
    sectionPt P D hT x ⟶ sectionPt P D hU y :=
  (fullyFaithful P).preimage m

theorem sectionHom_comp (m : pt P D hT x ⟶ pt P D hU y)
    (n : pt P D hU y ⟶ pt P D hV z) :
    sectionHom P D (m ≫ n) = sectionHom P D m ≫ sectionHom P D n :=
  (fullyFaithful P).preimage_comp _ _

/-- The base morphism of schemes below a morphism in the stack. -/
def base (m : pt P D hT x ⟶ pt P D hU y) : T ⟶ U :=
  (siteToOver B hS).map (sectionHom P D m).base

def value (m : pt P D hT x ⟶ pt P D hU y) : P.groupoid.arrows.obj.obj (op 𝕋) :=
  (P.groupoid.toGroupoidInFunctors.evaluationArrowEquiv (op 𝕋) _ _
    (sectionHom P D m).fiber).val

/-- The morphism of schemes naming the stack arrow. -/
def arrow (m : pt P D hT x ⟶ pt P D hU y) : T ⟶ D.derealization.arrows :=
  arrows D hT (value P D m)

theorem arrow_source (m : pt P D hT x ⟶ pt P D hU y) :
    arrow P D m ≫ D.derealization.source = x := by
  have hs : P.groupoid.source.hom.app (op 𝕋) (value P D m) = (objects D hT).symm x :=
    (P.groupoid.toGroupoidInFunctors.evaluationArrowEquiv (op 𝕋) _ _
      (sectionHom P D m).fiber).property.1
  rw [arrow, source, hs, Equiv.apply_symm_apply]

theorem arrow_target (m : pt P D hT x ⟶ pt P D hU y) :
    arrow P D m ≫ D.derealization.target = base P D m ≫ y := by
  have ht : P.groupoid.target.hom.app (op 𝕋) (value P D m) =
      P.groupoid.objects.obj.map (sectionHom P D m).base.op ((objects D hU).symm y) :=
    (P.groupoid.toGroupoidInFunctors.evaluationArrowEquiv (op 𝕋) _ _
      (sectionHom P D m).fiber).property.2
  rw [arrow, target, ht]
  exact (objects_natural D hT hU (sectionHom P D m).base _).trans
    (congrArg (base P D m ≫ ·) (Equiv.apply_symm_apply _ _))

theorem base_comp (m : pt P D hT x ⟶ pt P D hU y) (n : pt P D hU y ⟶ pt P D hV z) :
    base P D (m ≫ n) = base P D m ≫ base P D n := by
  rw [base, sectionHom_comp]
  exact (siteToOver B hS).map_comp (sectionHom P D m).base (sectionHom P D n).base

theorem ext {m n : pt P D hT x ⟶ pt P D hU y}
    (hb : base P D m = base P D n) (ha : arrow P D m = arrow P D n) : m = n := by
  have eq : sectionHom P D m = sectionHom P D n :=
    pointwiseHom_ext P.groupoid.toGroupoidInFunctors
      ((siteToOver B hS).map_injective hb) ((arrows D hT).injective ha)
  exact (fullyFaithful P).homEquiv.symm.injective eq

theorem arrow_comp (m : pt P D hT x ⟶ pt P D hU y)
    (n : pt P D hU y ⟶ pt P D hV z)
    (h : (base P D m ≫ arrow P D n) ≫ D.derealization.source =
      arrow P D m ≫ D.derealization.target) :
    arrow P D (m ≫ n) = D.derealization.compose (base P D m ≫ arrow P D n) (arrow P D m) h := by
  let g : 𝕋 ⟶ 𝕌 := (sectionHom P D m).base
  let a := P.groupoid.arrows.obj.map g.op (value P D n)
  let b := value P D m
  have hs : P.groupoid.source.hom.app (op 𝕋) a = P.groupoid.target.hom.app (op 𝕋) b := by
    apply (objects D hT).injective
    rw [← source, ← target]
    exact (congrArg (· ≫ D.derealization.source)
      (arrows_natural D hT hU g (value P D n))).trans h
  have he : value P D (m ≫ n) = P.groupoid.toGroupoidInFunctors.compose (op 𝕋) a b hs := by
    unfold value
    rw [sectionHom_comp]
    refine (pointwiseComp_arrow P.groupoid.toGroupoidInFunctors
      (sectionHom P D m) (sectionHom P D n)).trans ?_
    refine (Deformation.GroupoidInFunctors.evaluationArrowEquiv_comp _ _ _ _).trans ?_
    exact congrArg (P.groupoid.toGroupoidInFunctors.comp.app _)
      (Subtype.ext (Prod.ext (Deformation.evaluationMap_map_arrow _ _ _) rfl))
  have ha : arrows D hT a = base P D m ≫ arrow P D n := arrows_natural D hT hU g _
  have hc := compose D hT a b hs
    ((congrArg (· ≫ D.derealization.source) ha).trans h)
  rw [arrow, he, hc]
  exact groupoidCompose_arrow_eq _ _ _ _ _ _ ha rfl

theorem lift_iff (m : pt P D hT x ⟶ pt P D hU y) (g : T ⟶ U) :
    X.p.IsHomLift (schemeSiteMap B hS hT hU g) m ↔ base P D m = g := by
  let F : chart P ⥤ᵇ X := ⟨embedding P, embedding_over P⟩
  have he : F.map (sectionHom P D m) = m := (fullyFaithful P).map_preimage m
  have h := BasedFunctor.isHomLift_iff F (schemeSiteMap B hS hT hU g) (sectionHom P D m)
  rw [he] at h
  refine h.trans ?_
  have e : base P D m = g ↔ (chart P).p.map (sectionHom P D m) =
      schemeSiteMap B hS hT hU g := by
    refine Iff.trans ?_ (Functor.map_injective (F := siteToOver B hS)).eq_iff
    exact (show (siteToOver B hS).map (schemeSiteMap B hS hT hU g) = g from
      siteToOver_map_schemeSiteMap B hS hT hU g).symm ▸ Iff.rfl
  refine Iff.trans ?_ e.symm
  constructor
  · intro hl
    exact (@IsHomLift.eq_of_isHomLift _ _ _ _ (chart P).p (sectionPt P D hT x)
      (sectionPt P D hU y) (schemeSiteMap B hS hT hU g) (sectionHom P D m) hl).symm
  · intro hh
    rw [← hh]
    exact .map _

/-- Existence of a stack arrow with given base and underlying arrow. -/
theorem exists_arrow (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x)
    (ht : r ≫ D.derealization.target = g ≫ y) :
    ∃ m : pt P D hT x ⟶ pt P D hU y, base P D m = g ∧ arrow P D m = r := by
  let a := (arrows D hT).symm r
  let b := schemeSiteMap B hS hT hU g
  have hsrc : P.groupoid.source.hom.app (op (schemeSiteObject B hS hT)) a =
      (objects D hT).symm x := by
    apply (objects D hT).injective
    rw [← source, Equiv.apply_symm_apply]
    rw [Equiv.apply_symm_apply, hs]
  have htgt : P.groupoid.target.hom.app (op (schemeSiteObject B hS hT)) a =
      P.groupoid.objects.obj.map b.op ((objects D hU).symm y) := by
    apply (objects D hT).injective
    rw [← target, objects_natural D hT hU b, Equiv.apply_symm_apply]
    rw [siteToOver_map_schemeSiteMap B hS hT hU g, Equiv.apply_symm_apply, ht]
    rfl
  let k : sectionPt P D hT x ⟶ sectionPt P D hU y :=
    ⟨b, (P.groupoid.toGroupoidInFunctors.evaluationArrowEquiv _ _ _).symm ⟨a, hsrc, htgt⟩⟩
  let m : pt P D hT x ⟶ pt P D hU y := (embedding P).map k
  have he : sectionHom P D m = k := (fullyFaithful P).preimage_map _
  refine ⟨m, ?_, ?_⟩
  · rw [base, he]
    exact siteToOver_map_schemeSiteMap B hS hT hU g
  · rw [arrow, value, he]
    have ha : (P.groupoid.toGroupoidInFunctors.evaluationArrowEquiv _ _ _ k.fiber).val = a :=
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)
    exact (congrArg (arrows D hT) ha).trans (Equiv.apply_symm_apply _ _)

/-- The stack arrow specified by its base, underlying scheme arrow
and endpoint requirements. -/
def mkHom (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x)
    (ht : r ≫ D.derealization.target = g ≫ y) :
    pt P D hT x ⟶ pt P D hU y :=
  (exists_arrow P D hT hU g r hs ht).choose

theorem mkHom_base (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x)
    (ht : r ≫ D.derealization.target = g ≫ y) :
    base P D (mkHom P D hT hU g r hs ht) = g :=
  (exists_arrow P D hT hU g r hs ht).choose_spec.1

theorem mkHom_arrow (hT : B.Contains T.left) (hU : B.Contains U.left)
    (g : T ⟶ U) (r : T ⟶ D.derealization.arrows)
    (hs : r ≫ D.derealization.source = x)
    (ht : r ≫ D.derealization.target = g ≫ y) :
    arrow P D (mkHom P D hT hU g r hs ht) = r :=
  (exists_arrow P D hT hU g r hs ht).choose_spec.2

theorem lift_id_iff {x' : T ⟶ D.derealization.objects} (m : pt P D hT x ⟶ pt P D hT x') :
    X.p.IsHomLift (𝟙 𝕋) m ↔ base P D m = 𝟙 T := lift_iff P D m (𝟙 T)

end StackMHS.Descent.AtlasPoints
