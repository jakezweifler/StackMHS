module

public import StackMHS.Geometry.Presentation

/-!
# Pairs of groupoid presentations and their changes of charts

Take the arrow category before localization. A morphism is therefore a
strictly commuting square of Stacks homomorphisms. Invert squares whose
two vertical sides become isomorphisms of localized presentations.

There is a comparison functor to the arrow category of the original
localization. We make no assertion that this functor is an equivalence.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open StackMHS.Descent.Groupoid

namespace StackMHS.Presentation

/-- The scheme-valued simplicial nerve is functorial on presentations. -/
def nerveFunctor (S : Scheme.{0}) : Presentation S ⥤ SimplicialObject (SFT S) where
  obj P := nerve P.groupoid
  map f := nerveMap (hom f)
  map_id P := nerveMap_id (hom (𝟙 P)) rfl rfl
  map_comp f g := nerveMap_comp (hom f) (hom g) (hom (f ≫ g)) rfl rfl

abbrev Pair (S : Scheme.{0}) := Arrow (Presentation S)

namespace Pair

/-- Nerves of both ends, with the induced simplicial map. -/
abbrev nerves (S : Scheme.{0}) := (nerveFunctor S).mapArrow

/-- Changes on both ends, tested in the existing localization. -/
def changes (S : Scheme.{0}) : MorphismProperty (Pair S) := fun _ _ f =>
  IsIso ((Presentation.project S).map f.left) ∧ IsIso ((Presentation.project S).map f.right)

abbrev Localized (S : Scheme.{0}) := (changes S).Localization
abbrev project (S : Scheme.{0}) : Pair S ⥤ Localized S := (changes S).Q

variable {S : Scheme.{0}} {A B : Pair S} (f : A ⟶ B)

theorem isIso_project (h : changes S f) : IsIso ((project S).map f) :=
  (changes S).Q_inverts f h

theorem of_refinements (hl : refinements S f.left) (hr : refinements S f.right) :
    changes S f :=
  ⟨Presentation.isIso_project _ hl, Presentation.isIso_project _ hr⟩

theorem changes_iff :
    changes S f ↔ IsIso ((Presentation.project S).mapArrow.map f) := by
  constructor
  · intro h
    exact @Arrow.isIso_of_isIso_left_of_isIso_right _ _ _ _ _ h.1 h.2
  · intro h
    exact ⟨inferInstanceAs (IsIso ((Presentation.project S).mapArrow.map f).left),
      inferInstanceAs (IsIso ((Presentation.project S).mapArrow.map f).right)⟩

/-- Forget the strictly commuting lifts of the square. -/
def toArrows (S : Scheme.{0}) : Localized S ⥤ Arrow (Presentation.Localized S) :=
  Localization.Construction.lift (Presentation.project S).mapArrow
    (fun _ _ f h => (changes_iff f).mp h)

theorem toArrows_fac :
    project S ⋙ toArrows S = (Presentation.project S).mapArrow :=
  Localization.Construction.fac _ _

/-- Any span of compatible changes gives an isomorphism of localized pairs. -/
def zigzag {R : Pair S} (u : R ⟶ A) (v : R ⟶ B) (hu : changes S u) (hv : changes S v) :
    (project S).obj A ≅ (project S).obj B :=
  letI := isIso_project u hu
  letI := isIso_project v hv
  (asIso ((project S).map u)).symm ≪≫ asIso ((project S).map v)

end Pair

end StackMHS.Presentation
