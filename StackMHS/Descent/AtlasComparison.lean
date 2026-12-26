module

public import StackMHS.Descent.AtlasFunctor
public import StackMHS.Descent.GroupoidRestriction
public import StackMHS.Descent.StackPresentation

/-!
# Comparison of two Stacks presentations over a common chart

Take two presentations in the sense of Stacks 04TI of the same stack,
with separated finite-type scheme representatives for objects and
arrows. A pair of smooth surjections from a common SFT chart together
with an isomorphism of the corresponding objects over the chart gives
an actual span of fully faithful groupoid morphisms. Both legs induce
isomorphisms on the stable Betti cohomology groups.

Existence of this chart is a separate geometric assertion.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.Space AlgebraicGeometry.GroupoidInAlgebraicSpaces
open AlgebraicGeometry.Stack

universe v w

namespace StackMHS.Descent.AtlasPoints

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : BasedCategory.{v,w} (BigFppfOver B S hS)}
    {P : GroupoidPresentation B S hS X} {D : SchemePresentation P.groupoid}
    {Q : GroupoidPresentation B S hS X} {E : SchemePresentation Q.groupoid}
    {T U W : Over S} {hT : B.Contains T.left} {hU : B.Contains U.left}
    {hW : B.Contains W.left}
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}

open Stacks.Groupoids AlgebraicGeometry.GroupoidScheme
open StackMHS.Descent.Groupoid
open scoped StackMHS.Descent.Groupoid StackMHS.Descent.StackPresentation

namespace Link

variable (e : Link P D Q E hW p q)

/-- Restrict the comparison of two chart objects to an arbitrary test scheme. -/
def reindex (hT : B.Contains T.left) (x : T ⟶ W) :
    Link P D Q E hT (x ≫ p) (x ≫ q) where
  iso := asIso (e.component hT x)
  isOver := e.component_lift hT x

section Restriction

variable (R : Restriction D.derealization p)

theorem containsObjects (h : B.Contains W.left) : B.Contains R.groupoid.objects.left := by
  rw [R.objects_eq]
  exact h

theorem containsArrows (h : B.Contains W.left) : B.Contains R.groupoid.arrows.left := by
  rw [R.arrows_eq]
  exact B.contains_pullback_left _ _
    (B.contains_pullback_left p D.derealization.target h D.containsArrows)
    (B.contains_pullback_left D.derealization.source p D.containsArrows h)

/-- The given comparison, read over the object scheme of the restriction. -/
def atRestriction : Link P D Q E (containsObjects R hW)
    R.hom.mapObjects (eqToHom R.objects_eq ≫ q) := by
  rw [R.mapObjects_eq]
  exact e.reindex _ _

def toSecond : GroupoidScheme.Hom R.groupoid E.derealization :=
  (e.atRestriction R).hom R.hom (containsArrows R hW)

theorem toSecond_objects : (e.toSecond R).mapObjects = eqToHom R.objects_eq ≫ q := rfl

def toSecondFullyFaithful (T : Over S) : ((e.toSecond R).evaluation T).FullyFaithful :=
  (e.atRestriction R).fullyFaithful R.hom (containsArrows R hW) (restrictionFullyFaithful R) T

end Restriction

/-- The second leg of the comparison. The first is the Stacks restriction. -/
abbrev second : GroupoidScheme.Hom (restrict D.derealization p).groupoid E.derealization :=
  e.toSecond (restrict D.derealization p)

def secondFullyFaithful (T : Over S) : (e.second.evaluation T).FullyFaithful :=
  e.toSecondFullyFaithful _ T

theorem second_smooth [Smooth q.left] : Smooth e.second.mapObjects.left := by
  let R := restrict D.derealization p
  have : IsIso (eqToHom R.objects_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.objects_eq)))
  change Smooth (eqToHom R.objects_eq ≫ q).left
  rw [Over.comp_left]
  infer_instance

theorem second_surjective [Surjective q.left] : Surjective e.second.mapObjects.left := by
  let R := restrict D.derealization p
  have : IsIso (eqToHom R.objects_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.objects_eq)))
  change Surjective (eqToHom R.objects_eq ≫ q).left
  rw [Over.comp_left]
  infer_instance

variable [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom] [IsSFT W.hom]
    (s : S.pt ℂ) (R : Type) [Ring R] (a : ℤ)

theorem bijective_second [Smooth q.left] [Surjective q.left] :
    Function.Bijective (SimplicialBetti.pullB s R a (Groupoid.nerveMap e.second)) := by
  have := e.second_smooth
  have := e.second_surjective
  exact bijective_nerveMap e.second s R a e.secondFullyFaithful

variable [Smooth p.left] [Surjective p.left] [Smooth q.left] [Surjective q.left]

open SimplicialBetti

/-- Betti comparison between the two presentations of X. -/
def comparison : HB s R (StackPresentation.nerve P D) a ≃ₗ[R]
    HB s R (StackPresentation.nerve Q E) a :=
  (LinearEquiv.ofBijective _ (bijective_restriction D.derealization p s R a)).trans
    (LinearEquiv.ofBijective _ (e.bijective_second s R a)).symm

/-- The comparison is characterized by equal pullbacks to the common groupoid. -/
theorem comparison_spec (u : HB s R (StackPresentation.nerve P D) a) :
    pullB s R a (Groupoid.nerveMap e.second) (e.comparison s R a u) =
      pullB s R a (Groupoid.nerveMap (restrict D.derealization p).hom) u :=
  (LinearEquiv.ofBijective _ (e.bijective_second s R a)).apply_symm_apply _

end Link

end StackMHS.Descent.AtlasPoints
