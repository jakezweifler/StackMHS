module

public import StackMHS.Descent.GroupoidMorita
public import Mathlib.CategoryTheory.Localization.Construction

/-!
# The category of separated finite-type groupoid presentations

Use the pinned Stacks groupoid schemes and their actual homomorphisms.
We invert two kinds of fully faithful functors. One is smooth surjective
on objects and the other admits a section on objects. In the localization
all internally 2-isomorphic morphisms agree, by factoring through the
arrow groupoid. We make no claim here that the localization is the
category of all Deligne–Mumford stacks.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Groupoids
open StackMHS.Descent.Groupoid

namespace StackMHS

/-- A scheme groupoid with separated finite-type objects and arrows. -/
structure Presentation (S : Scheme.{0}) where
  groupoid : GroupoidScheme S
  [objects : IsSFT groupoid.objects.hom]
  [arrows : IsSFT groupoid.arrows.hom]

namespace Presentation

attribute [instance] objects arrows

variable {S : Scheme.{0}} {P Q R : Presentation S}

def of (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom] :
    Presentation S := ⟨G⟩

instance : Category (Presentation S) where
  Hom P Q := GroupoidScheme.Hom P.groupoid Q.groupoid
  id P := AlgebraicGeometry.GroupoidScheme.Hom.id P.groupoid
  comp f g := AlgebraicGeometry.GroupoidScheme.Hom.comp f g
  id_comp _ := CartesianOver.groupoidHom_ext _ _ (Category.id_comp _) (Category.id_comp _)
  comp_id _ := CartesianOver.groupoidHom_ext _ _ (Category.comp_id _) (Category.comp_id _)
  assoc _ _ _ := CartesianOver.groupoidHom_ext _ _ (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- Read a morphism as a Stacks homomorphism. -/
abbrev hom (f : P ⟶ Q) : GroupoidScheme.Hom P.groupoid Q.groupoid := f

/-- Fully faithful changes of presentation coming either from smooth
surjections or from split maps on objects. -/
def refinements (S : Scheme.{0}) : MorphismProperty (Presentation S) := fun _ _ f =>
  Nonempty (∀ T, ((hom f).evaluation T).FullyFaithful) ∧
    ((Smooth (hom f).mapObjects.left ∧ Surjective (hom f).mapObjects.left) ∨
     ∃ b, b ≫ (hom f).mapObjects = 𝟙 _)

/-- Presentations with the changes of presentation formally inverted. -/
abbrev Localized (S : Scheme.{0}) := (refinements S).Localization

/-- The projection to the category with refinements inverted. -/
abbrev project (S : Scheme.{0}) : Presentation S ⥤ Localized S := (refinements S).Q

theorem isIso_project (f : P ⟶ Q) (hf : refinements S f) : IsIso ((project S).map f) :=
  (refinements S).Q_inverts f hf

/-- The arrow groupoid factors both maps through a single split refinement.
The two endpoint maps agree after applying any functor inverting refinements. -/
theorem map_eq_of_twoIso {C : Type*} [Category* C] (F : Presentation S ⥤ C)
    (hF : (refinements S).IsInvertedBy F) {f g : P ⟶ Q}
    (α : TwoIso (hom f) (hom g)) : F.map f = F.map g := by
  let X := AlgebraicGeometry.GroupoidScheme.restrict Q.groupoid Q.groupoid.source
  let A := of X.groupoid
  let p : A ⟶ Q := X.hom
  let q : A ⟶ Q := endpoint X
  obtain ⟨k, hk, hk'⟩ := factor_twoIso X
    (TwoIso.refl (AlgebraicGeometry.GroupoidScheme.Hom.id Q.groupoid))
  let b : Q ⟶ A := k
  have hb : b ≫ p = 𝟙 Q := hk
  have hb' : b ≫ q = 𝟙 Q := hk'
  have hp : refinements S p :=
    ⟨⟨restrictionFullyFaithful X⟩, Or.inr ⟨k.mapObjects, congrArg (fun u => u.mapObjects) hk⟩⟩
  have := hF p hp
  have he : F.map b = inv (F.map p) := by
    apply (cancel_mono (F.map p)).mp
    rw [← F.map_comp, hb, F.map_id, IsIso.inv_hom_id]
  have heq : F.map p = F.map q := by
    apply (cancel_epi (inv (F.map p))).mp
    rw [← he, ← F.map_comp, ← F.map_comp, hb, hb']
  obtain ⟨d, hd, hd'⟩ := factor_twoIso X α
  let a : P ⟶ A := d
  have h₁ : a ≫ p = f := hd
  have h₂ : a ≫ q = g := hd'
  rw [← h₁, ← h₂, F.map_comp, F.map_comp, heq]

theorem project_eq_of_twoIso {f g : P ⟶ Q} (α : TwoIso (hom f) (hom g)) :
    (project S).map f = (project S).map g :=
  map_eq_of_twoIso _ (refinements S).Q_inverts α

/-- A fully faithful functor for which the target map on pairs
(x, F(x) ⟶ y) is smooth surjective is sent to an isomorphism by *any*
functor inverting refinements. The comparison uses the two projections
of the transporter groupoid and their canonical 2-isomorphism. -/
theorem map_isIso_of_morita {C : Type*} [Category* C] (F : Presentation S ⥤ C)
    (hF : (refinements S).IsInvertedBy F) (f : P ⟶ Q)
    (hf : ∀ T, ((hom f).evaluation T).FullyFaithful)
    [Smooth (reach (hom f)).left] [Surjective (reach (hom f)).left] :
    IsIso (F.map f) := by
  have := isSFT_pullback (IsPullback.of_hasPullback (hom f).mapObjects Q.groupoid.source)
  let X := AlgebraicGeometry.GroupoidScheme.restrict P.groupoid
    (pullback.fst (hom f).mapObjects Q.groupoid.source)
  let A := of X.groupoid
  let p : A ⟶ P := X.hom
  let q : A ⟶ Q := Descent.Groupoid.project (hom f) X
  have hp : refinements S p :=
    ⟨⟨restrictionFullyFaithful X⟩,
      Or.inr ⟨identitySection (hom f) X, identitySection_mapObjects (hom f) X⟩⟩
  have hq : refinements S q :=
    ⟨⟨projectFullyFaithful (hom f) X hf⟩,
      Or.inl ⟨project_smooth (hom f) X, project_surjective (hom f) X⟩⟩
  have e := map_eq_of_twoIso F hF (f := p ≫ f) (g := q) (projectTwoIso (hom f) X)
  have := hF p hp
  have := hF q hq
  rw [F.map_comp] at e
  have hfq : F.map f = inv (F.map p) ≫ F.map q := by
    rw [← e, IsIso.inv_hom_id_assoc]
  rw [hfq]
  infer_instance

theorem isIso_project_of_morita (f : P ⟶ Q)
    (hf : ∀ T, ((hom f).evaluation T).FullyFaithful)
    [Smooth (reach (hom f)).left] [Surjective (reach (hom f)).left] :
    IsIso ((project S).map f) :=
  map_isIso_of_morita _ (refinements S).Q_inverts f hf

end Presentation
end StackMHS
