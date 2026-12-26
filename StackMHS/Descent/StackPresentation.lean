module

public import StackMHS.Descent.GroupoidNerve
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealizationComparison
public import StacksFrontier.AlgebraicGeometry.Stacks.GroupoidPresentation

/-!
# The Betti nerve of a scheme presentation on the big fppf site

A Stacks presentation (Tag 04TI) is a smooth groupoid in algebraic spaces
and an equivalence from its quotient stack. We use its de-realization
when explicit schemes represent the object and arrow spaces. The schemes
must be separated and of finite type over the base to obtain an SFT nerve.
Both source and target are smooth by the chart test in Tag 03ZC.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open GroupoidInAlgebraicSpaces (SchemePresentation)
open scoped Simplicial

universe v w

namespace StackMHS.Descent.StackPresentation

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {Z : AlgebraicSpaces B S hS} {G : GroupoidInAlgebraicSpaces B S hS Z}
    (D : SchemePresentation G)

scoped instance objectsSFT [IsSFT D.objects.hom] :
    IsSFT D.derealization.objects.hom := inferInstanceAs (IsSFT D.objects.hom)

scoped instance arrowsSFT [IsSFT D.arrows.hom] :
    IsSFT D.derealization.arrows.hom := inferInstanceAs (IsSFT D.arrows.hom)

theorem source_smooth (hs : Space.IsSmooth B S hS G.source.hom) :
    Smooth D.derealization.source.left := by
  apply hs _ _ D.arrowsIso.inv D.objectsIso.inv
    (Space.schemeSiteMap B hS D.containsArrows D.containsObjects D.source)
    (Space.presheaf_etale_of_iso B S hS D.arrowsIso.symm)
    (Space.presheaf_etale_of_iso B S hS D.objectsIso.symm)
  rw [D.yoneda_source]
  simp

theorem target_smooth (hs : Space.IsSmooth B S hS G.target.hom) :
    Smooth D.derealization.target.left := by
  apply hs _ _ D.arrowsIso.inv D.objectsIso.inv
    (Space.schemeSiteMap B hS D.containsArrows D.containsObjects D.target)
    (Space.presheaf_etale_of_iso B S hS D.arrowsIso.symm)
    (Space.presheaf_etale_of_iso B S hS D.objectsIso.symm)
  rw [D.yoneda_target]
  simp

/-- Over the standard terminal space the original groupoid is recovered
upon realizing the resulting groupoid scheme. -/
def realizationIso {G : GroupoidInAlgebraicSpaces B S hS (Space.terminalSpace B S hS)}
    (P : SchemePresentation G) :
    GroupoidInAlgebraicSpaces.Iso G
      (P.derealization.realization B hS P.containsObjects P.containsArrows P.containsPairs) :=
  P.realizationIso _ _ _

variable {𝒳 : BasedCategory.{v,w} (BigFppfOver B S hS)}
    (P : Stack.GroupoidPresentation B S hS 𝒳)
    (Q : SchemePresentation P.groupoid)

/-- Smoothness of the two face maps, read on the representing schemes. -/
theorem smooth : Smooth Q.derealization.source.left ∧ Smooth Q.derealization.target.left :=
  ⟨source_smooth Q P.smooth.1, target_smooth Q P.smooth.2⟩

/-- The SFT nerve attached to the specified Stacks quotient presentation. -/
abbrev nerve [IsSFT Q.objects.hom] [IsSFT Q.arrows.hom] : SimplicialObject (SFT S) :=
  Groupoid.nerve Q.derealization

end StackMHS.Descent.StackPresentation
