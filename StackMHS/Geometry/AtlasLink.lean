module

public import StackMHS.Geometry.Presentation
public import StackMHS.Descent.AtlasComparison

/-!
# Comparing two presentations of a stack

Suppose two Stacks groupoid presentations of the same based category
are represented by SFT schemes. Given a common SFT chart with smooth
surjective projections and an isomorphism in the stack over that chart,
the resulting span is invertible in the localization of presentations.
The underlying arrows are the two fully faithful maps from the restriction
to the common chart.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open GroupoidInAlgebraicSpaces (SchemePresentation)
open StackMHS.Descent.Groupoid AlgebraicGeometry.GroupoidScheme
open scoped StackMHS.Descent.Groupoid StackMHS.Descent.StackPresentation

universe v w

namespace StackMHS.Descent.AtlasPoints.Link

variable {S : Scheme.{0}} {B : BigFppfSite.{0}} {hS : B.Contains S}
    {𝒳 : BasedCategory.{v,w} (BigFppfOver B S hS)}
    {P : Stack.GroupoidPresentation B S hS 𝒳} {D : SchemePresentation P.groupoid}
    {Q : Stack.GroupoidPresentation B S hS 𝒳} {E : SchemePresentation Q.groupoid}
    {W : Over S} {hW : B.Contains W.left}
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}
    (e : Link P D Q E hW p q)
    [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom] [IsSFT W.hom]
    [Smooth p.left] [Surjective p.left] [Smooth q.left] [Surjective q.left]

/-- First leg of the span of refinements. -/
def firstIso :
    (Presentation.project S).obj (Presentation.of (restrict D.derealization p).groupoid) ≅
    (Presentation.project S).obj (Presentation.of D.derealization) := by
  let r := restrict D.derealization p
  let a : Presentation.of r.groupoid ⟶ Presentation.of D.derealization := r.hom
  have := Presentation.isIso_project a
    ⟨⟨restrictionFullyFaithful r⟩, Or.inl ⟨restriction_smooth r, restriction_surjective r⟩⟩
  exact asIso ((Presentation.project S).map a)

def secondIso :
    (Presentation.project S).obj (Presentation.of (restrict D.derealization p).groupoid) ≅
    (Presentation.project S).obj (Presentation.of E.derealization) := by
  let b : Presentation.of (restrict D.derealization p).groupoid ⟶
    Presentation.of E.derealization := e.second
  have := Presentation.isIso_project b
    ⟨⟨e.secondFullyFaithful⟩, Or.inl ⟨e.second_smooth, e.second_surjective⟩⟩
  exact asIso ((Presentation.project S).map b)

/-- Direction chosen so contravariance compares P-cohomology to Q-cohomology. -/
def modelIso :
    (Presentation.project S).obj (Presentation.of E.derealization) ≅
      (Presentation.project S).obj (Presentation.of D.derealization) :=
  e.secondIso.symm ≪≫ firstIso (p := p)

end StackMHS.Descent.AtlasPoints.Link
