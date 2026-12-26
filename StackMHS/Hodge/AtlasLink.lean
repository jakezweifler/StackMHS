module

public import StackMHS.Hodge.StackPresentation
public import StackMHS.Geometry.AtlasLink

/-!
# Comparing the mixed Hodge structures on two presentations of a stack

Suppose two Stacks groupoid presentations of the same based category
are represented by SFT schemes. Given a common SFT chart with smooth
surjective projections and an isomorphism in the stack over that chart,
the resulting span is invertible in the localization of presentations.
Its pullback on cohomology is the concrete Betti comparison and is an
isomorphism of mixed Hodge structures.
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

/-- A common chart gives an actual change of presentation for the localized functor. -/
def chartIso : cohomology s i P D ≅ cohomology s i Q E :=
  compare s i e.modelIso

theorem chartIso_spec :
    (chartIso s i e).hom ≫ GroupoidBetti.pull s i e.second =
      GroupoidBetti.pull s i (restrict D.derealization p).hom := by
  let F := Presentation.localized s i
  let u := Link.firstIso (p := p)
  let v := e.secondIso
  let r := restrict D.derealization p
  let a : Presentation.of r.groupoid ⟶ Presentation.of D.derealization := r.hom
  let b : Presentation.of r.groupoid ⟶ Presentation.of E.derealization := e.second
  have ha : F.map u.hom.op = GroupoidBetti.pull s i r.hom := Presentation.localized_map s i a
  have hb : F.map v.hom.op = GroupoidBetti.pull s i e.second := Presentation.localized_map s i b
  change F.map (v.inv ≫ u.hom).op ≫ GroupoidBetti.pull s i e.second =
    GroupoidBetti.pull s i r.hom
  have hv : F.map (v.inv ≫ u.hom).op ≫ F.map v.hom.op = F.map u.hom.op := by
    rw [← F.map_comp, ← op_comp, Iso.hom_inv_id_assoc]
  exact (congrArg (F.map (v.inv ≫ u.hom).op ≫ ·) hb.symm).trans (hv.trans ha)

theorem chartIso_apply (x : cohomology s i P D) :
    MHSCat.hom (chartIso s i e).hom x = e.comparison (Sp.pt s) ℚ i x := by
  apply (e.bijective_second (Sp.pt s) ℚ i).injective
  refine Eq.trans ?_ (e.comparison_spec (Sp.pt s) ℚ i x).symm
  exact congrArg (fun f => MHSCat.hom f x) (chartIso_spec s i e)

end StackMHS.PresentedStack
