module

public import StackMHS.Descent.QuotientPointwise
public import StacksFrontier.CategoryTheory.Sites.Stackification.UniversalPropertyUniqueness

/-!
# Functoriality of the Stacks quotient morphism

Use the functor on points to compare the restrictions of two maps
of quotient stacks. Stacks 04W9 extends the comparison to a natural
isomorphism over the site. No smoothness or SFT assumptions are
needed at this stage.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Stack AlgebraicGeometry.Space

namespace StackMHS.Descent.StackQuotient

section
universe u v r s t i j k
variable {C : Type u} [Category.{v} C] {X : BasedCategory.{r,i} C}
    {Y : BasedCategory.{s,j} C} {Z : BasedCategory.{t,k} C}

/-- Left whiskering with independent universe levels. -/
def left (F : X ⥤ᵇ Y) {G H : Y ⥤ᵇ Z} (e : G ≅ H) :
    BasedFunctor.comp F G ≅ BasedFunctor.comp F H :=
  BasedNatIso.mkNatIso
    (Functor.isoWhiskerLeft F.toFunctor ((BasedNatTrans.forgetful _ _).mapIso e))
    (BasedCategory.whiskerLeft F e.hom).isHomLift'

/-- Right whiskering with independent universe levels. -/
def right {F G : X ⥤ᵇ Y} (e : F ≅ G) (H : Y ⥤ᵇ Z) :
    BasedFunctor.comp F H ≅ BasedFunctor.comp G H :=
  BasedNatIso.mkNatIso
    (Functor.isoWhiskerRight ((BasedNatTrans.forgetful _ _).mapIso e) H.toFunctor)
    (BasedCategory.whiskerRight e.hom H).isHomLift'

theorem based_ext {F G : X ⥤ᵇ Y} (h : F.toFunctor = G.toFunctor) : F = G := by
  cases F
  cases G
  cases h
  rfl

end

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {Z : AlgebraicSpaces B S hS} {G H K : GroupoidInAlgebraicSpaces B S hS Z}

open CategoryTheory.Functor (FibredMor restrictMor)

/-- Extend a 2-isomorphism from the pointwise groupoid to the stack.
The presentation used by Stacks for stackification is the same pointwise
groupoid with a universe lift on its morphisms. -/
def extendIso {M N : quotientStack G ⥤ᵇ quotientStack H}
    (e : BasedFunctor.comp (pointwiseToQuotientStackBased G) M ≅
      BasedFunctor.comp (pointwiseToQuotientStackBased G) N) : M ≅ N := by
  haveI := (isFiberedInGroupoids_quotientPrestack G).isFibered
  haveI := (isStack_quotientStack G).isFibered
  haveI := (isStack_quotientStack H).isFibered
  let L : FibredMor (quotientStack G).p (quotientStack H).p :=
    ⟨M.toFunctor, (isFiberedInGroupoids_quotientStack H).isFibredOneMorphism M.w⟩
  let R : FibredMor (quotientStack G).p (quotientStack H).p :=
    ⟨N.toFunctor, (isFiberedInGroupoids_quotientStack H).isFibredOneMorphism N.w⟩
  let P := Functor.Stackification.restrictEquivalence
    (isFibredOneMorphism_toQuotientStack G) (isLocallyBijective_toQuotientStack G)
    (fun U x y => (isStack_quotientStack H).isMorSheaf U x y)
    (essImage_toQuotientStack G) (isStack_quotientStack H).hasEffectiveDescent
  let α : P.functor.obj L ≅ P.functor.obj R := FibredMor.isoMk
    (Functor.isoWhiskerLeft (quotientPrestackEquivalence G).inverse
      ((BasedNatTrans.forgetful _ _).mapIso e))
    (fun x => e.hom.isHomLift' ((quotientPrestackEquivalence G).inverse.obj x))
  let β := P.fullyFaithfulFunctor.preimageIso α
  exact BasedNatIso.mkNatIso
    ⟨β.hom.trans, β.inv.trans, congrArg FibredMor.Hom.trans β.hom_inv_id,
      congrArg FibredMor.Hom.trans β.inv_hom_id⟩ β.hom.isHomLift

attribute [local implicit_reducible] Bicategory.InducedBicategory
  Functor.toPseudofunctor' pseudofunctorOfIsLocallyDiscrete Quiver.Hom.toLoc
  BasedCategory.ofFunctor Grpd.forgetToCat Grpd.of BasedFunctor.comp BasedFunctor.id

section
local notation "X" => presheafOfGroupoids (evaluationGroupoidFunctor G.toGroupoidInFunctors)
local notation "Y" => presheafOfGroupoids (evaluationGroupoidFunctor H.toGroupoidInFunctors)
local notation "W" => presheafOfGroupoids (evaluationGroupoidFunctor K.toGroupoidInFunctors)

theorem pointwise_id (f : GroupoidInAlgebraicSpaces.Hom G G)
    (ho : f.toGroupoidHom.mapObjects = 𝟙 G.objects.obj)
    (ha : f.toGroupoidHom.mapArrows = 𝟙 G.arrows.obj) :
    quotientPointwiseMap f = BasedFunctor.id X := by
  have hx (x : (X).obj) : (quotientPointwiseMap f).obj x = x := by
    have h := quotientPointwiseMap_obj_fiber f x
    rw [ho] at h
    exact congrArg (fun z => (⟨x.base, z⟩ : (X).obj)) h
  refine based_ext (CategoryTheory.Functor.ext hx ?_)
  intro x y m
  have e := pointwise_naturality f m (hx x) (hx y) m (HEq.rfl) (by rw [ha]; rfl)
  change _ = eqToHom (hx x) ≫ m ≫ eqToHom (hx y).symm
  rw [← Category.assoc, ← e, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem pointwise_comp (f : GroupoidInAlgebraicSpaces.Hom G H)
    (g : GroupoidInAlgebraicSpaces.Hom H K) (h : GroupoidInAlgebraicSpaces.Hom G K)
    (ho : h.toGroupoidHom.mapObjects = f.toGroupoidHom.mapObjects ≫ g.toGroupoidHom.mapObjects)
    (ha : h.toGroupoidHom.mapArrows = f.toGroupoidHom.mapArrows ≫ g.toGroupoidHom.mapArrows) :
    quotientPointwiseMap h = BasedFunctor.comp (quotientPointwiseMap f) (quotientPointwiseMap g) := by
  have hx (x : (X).obj) : (quotientPointwiseMap h).obj x =
      (quotientPointwiseMap g).obj ((quotientPointwiseMap f).obj x) := by
    have h₁ := quotientPointwiseMap_obj_fiber h x
    rw [ho] at h₁
    have h₂ := quotientPointwiseMap_obj_fiber g ((quotientPointwiseMap f).obj x)
    have h₃ := congrArg (g.toGroupoidHom.mapObjects.app (op x.base))
      (quotientPointwiseMap_obj_fiber f x)
    exact congrArg (fun z => (⟨x.base, z⟩ : (W).obj)) (h₁.trans (h₂.trans h₃).symm)
  refine based_ext (CategoryTheory.Functor.ext hx ?_)
  intro x y m
  let n := (quotientPointwiseMap g).map ((quotientPointwiseMap f).map m)
  have hh := quotientPointwiseMap_arrow g ((quotientPointwiseMap f).map m)
  have hg := congrArg (g.toGroupoidHom.mapArrows.app (op x.base))
    (quotientPointwiseMap_arrow f m)
  have e := pointwise_naturality h m (hx x) (hx y) n (HEq.rfl)
    (by rw [ha]; exact heq_of_eq (hh.trans hg).symm)
  change _ = eqToHom (hx x) ≫ n ≫ eqToHom (hx y).symm
  rw [← Category.assoc, ← e, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end

/-- An identity map of groupoids induces the identity map of stacks up to 2-isomorphism. -/
def idIso (f : GroupoidInAlgebraicSpaces.Hom G G)
    (ho : f.toGroupoidHom.mapObjects = 𝟙 G.objects.obj)
    (ha : f.toGroupoidHom.mapArrows = 𝟙 G.arrows.obj) :
    quotientStackMap f ≅ BasedFunctor.id (quotientStack G) :=
  extendIso ((quotientStackMap_commutes f).symm ≪≫
    right (eqToIso (pointwise_id f ho ha)) (pointwiseToQuotientStackBased G))

/-- A composite of maps of groupoids induces the composite of the
corresponding maps of stacks up to 2-isomorphism. -/
def compIso (f : GroupoidInAlgebraicSpaces.Hom G H)
    (g : GroupoidInAlgebraicSpaces.Hom H K) (h : GroupoidInAlgebraicSpaces.Hom G K)
    (ho : h.toGroupoidHom.mapObjects = f.toGroupoidHom.mapObjects ≫ g.toGroupoidHom.mapObjects)
    (ha : h.toGroupoidHom.mapArrows = f.toGroupoidHom.mapArrows ≫ g.toGroupoidHom.mapArrows) :
    quotientStackMap h ≅ BasedFunctor.comp (quotientStackMap f) (quotientStackMap g) :=
  extendIso ((quotientStackMap_commutes h).symm ≪≫
    right (eqToIso (pointwise_comp f g h ho ha)) (pointwiseToQuotientStackBased K) ≪≫
    left (quotientPointwiseMap f) (quotientStackMap_commutes g) ≪≫
    right (quotientStackMap_commutes f) (quotientStackMap g))

end StackMHS.Descent.StackQuotient
