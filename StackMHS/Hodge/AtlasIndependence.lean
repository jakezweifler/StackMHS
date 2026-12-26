module

public import StackMHS.Hodge.AtlasLink
public import StackMHS.Descent.AtlasIndependence

/-!
# Independence of the mixed Hodge comparison on two presentations

For two Stacks presentations admitting a common chart, the comparison
does not depend on the chart or the isomorphism chosen over it.
The cocycle property holds for three independently chosen comparisons.
This applies the localized geometric theorem to all degrees.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open GroupoidInAlgebraicSpaces (SchemePresentation)
open StackMHS.Descent.Groupoid AlgebraicGeometry.GroupoidScheme
open scoped StackMHS.Descent.Groupoid StackMHS.Descent.StackPresentation

universe v w

namespace StackMHS.PresentedStack

open Descent.AtlasPoints

variable {K : Type} [Field K] {B : BigFppfSite.{0}} {hS : B.Contains (Sp K)}
    {𝒳 : BasedCategory.{v,w} (BigFppfOver B (Sp K) hS)}
    (s : K →+* ℂ) (i : ℤ)
    {P : Stack.GroupoidPresentation B (Sp K) hS 𝒳} {D : SchemePresentation P.groupoid}
    {Q : Stack.GroupoidPresentation B (Sp K) hS 𝒳} {E : SchemePresentation Q.groupoid}
    {W : Over (Sp K)} {hW : B.Contains W.left}
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}
    (e : Link P D Q E hW p q)
    [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom] [IsSFT W.hom]
    [Smooth p.left] [Surjective p.left] [Smooth q.left] [Surjective q.left]

/-- Independence of the common refinement and of the vertical isomorphism. -/
theorem chartIso_eq {W' : Over (Sp K)} {hW' : B.Contains W'.left}
    {p' : W' ⟶ D.derealization.objects} {q' : W' ⟶ E.derealization.objects}
    [IsSFT W'.hom] [Smooth p'.left] [Surjective p'.left]
    [Smooth q'.left] [Surjective q'.left] (e' : Link P D Q E hW' p' q') :
    chartIso s i e = chartIso s i e' :=
  congrArg (compare s i (P := Q) (Q := E) (R := P) (T := D)) (e.modelIso_eq e')

@[simp] theorem chartIso_symm : chartIso s i e.symm = (chartIso s i e).symm := by
  unfold chartIso
  rw [e.modelIso_symm]
  rfl

@[simp] theorem chartIso_self {r : W ⟶ D.derealization.objects}
    [Smooth r.left] [Surjective r.left] (d : Link P D P D hW p r) :
    chartIso s i d = Iso.refl _ := by
  unfold chartIso compare
  rw [d.modelIso_self]
  exact Iso.ext ((Presentation.localized s i).map_id _)

/-- Cocycle for three presentations, without a common triple refinement
among the hypotheses of the theorem. -/
theorem chartIso_trans {R : Stack.GroupoidPresentation B (Sp K) hS 𝒳}
    {F : SchemePresentation R.groupoid} [IsSFT F.objects.hom] [IsSFT F.arrows.hom]
    {U T : Over (Sp K)} {hU : B.Contains U.left} {hT : B.Contains T.left}
    {p' : U ⟶ E.derealization.objects} {q' : U ⟶ F.derealization.objects}
    [IsSFT U.hom] [Smooth p'.left] [Surjective p'.left] [Smooth q'.left] [Surjective q'.left]
    (e' : Link Q E R F hU p' q')
    {u : T ⟶ D.derealization.objects} {v : T ⟶ F.derealization.objects}
    [IsSFT T.hom] [Smooth u.left] [Surjective u.left] [Smooth v.left] [Surjective v.left]
    (e'' : Link P D R F hT u v) :
    chartIso s i e ≪≫ chartIso s i e' = chartIso s i e'' := by
  unfold chartIso
  exact (compare_trans s i e'.modelIso e.modelIso).symm.trans
    (congrArg (compare s i (P := R) (Q := F) (R := P) (T := D)) (e.modelIso_trans e' e''))

end StackMHS.PresentedStack
