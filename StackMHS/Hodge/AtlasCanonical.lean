module

public import StackMHS.Geometry.AtlasCanonical
public import StackMHS.Hodge.AtlasIndependence

/-!
# Canonical MHS comparison for presentations of an algebraic stack

For a stack on the big fppf site of Spec K in the universes supported
by the Stacks presentation atlas theorem, the stable nerve MHS is
independent of the Stacks groupoid presentation with SFT scheme
representatives of objects and arrows. The comparisons are canonical
and compatible with a third model. No chart or descent hypothesis is
needed as an additional input.

This is a comparison on the nerves. An identification with a separate
intrinsic definition of stack cohomology needs further work.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Stack
open GroupoidInAlgebraicSpaces (SchemePresentation)
open StackMHS.Descent.AtlasSpace StackMHS.Descent.AtlasPoints
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.PresentedStack

variable {B : BigFppfSite.{0}} {K : Type} [Field K] {hS : B.Contains (Sp K)}
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B (Sp K) hS)}
    (s : K →+* ℂ) (i : ℤ)
    (P : GroupoidPresentation B (Sp K) hS X.val) (D : SchemePresentation P.groupoid)
    (Q : GroupoidPresentation B (Sp K) hS X.val) (E : SchemePresentation Q.groupoid)
    (R : GroupoidPresentation B (Sp K) hS X.val) (F : SchemePresentation R.groupoid)
    [IsSFT D.objects.hom] [IsSFT D.arrows.hom]
    [IsSFT E.objects.hom] [IsSFT E.arrows.hom]
    [IsSFT F.objects.hom] [IsSFT F.arrows.hom]
    (hX : IsAlgebraicStack.{0,w} B (Sp K) hS X.val)

/-- Canonical comparison independently of any common refinement. -/
def canonical : cohomology s i P D ≅ cohomology s i Q E :=
  compare s i (canonicalIso P D Q E hX)

/-- Every explicit comparison through a common chart gives this map. -/
theorem canonical_eq {W : Over (Sp K)} {hW : B.Contains W.left}
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}
    [IsSFT W.hom] [Smooth p.left] [Surjective p.left] [Smooth q.left] [Surjective q.left]
    (e : Link P D Q E hW p q) : canonical s i P D Q E hX = chartIso s i e :=
  congrArg (compare s i (P := Q) (Q := E) (R := P) (T := D)) (canonicalIso_eq P D Q E hX e)

@[simp] theorem canonical_self : canonical s i P D P D hX = Iso.refl _ := by
  unfold canonical compare
  rw [canonicalIso_self]
  exact Iso.ext ((Presentation.localized s i).map_id _)

@[simp] theorem canonical_symm :
    (canonical s i P D Q E hX).symm = canonical s i Q E P D hX := by
  unfold canonical
  rw [← canonicalIso_symm]
  rfl

theorem canonical_trans :
    canonical s i P D Q E hX ≪≫ canonical s i Q E R F hX = canonical s i P D R F hX :=
  (compare_trans s i (canonicalIso Q E R F hX) (canonicalIso P D Q E hX)).symm.trans
    (congrArg (compare s i (P := R) (Q := F) (R := P) (T := D))
      (canonicalIso_trans P D Q E R F hX))

/-- On the underlying rational vector space these are the ordinary Betti comparisons. -/
theorem canonical_apply {W : Over (Sp K)} {hW : B.Contains W.left}
    {p : W ⟶ D.derealization.objects} {q : W ⟶ E.derealization.objects}
    [IsSFT W.hom] [Smooth p.left] [Surjective p.left] [Smooth q.left] [Surjective q.left]
    (e : Link P D Q E hW p q) (x : cohomology s i P D) :
    MHSCat.hom (canonical s i P D Q E hX).hom x = e.comparison (Sp.pt s) ℚ i x := by
  rw [canonical_eq s i P D Q E hX e]
  exact chartIso_apply s i e x

theorem canonical_weight (n : ℤ) :
    ((mixed s i P D).W n).map (MHSCat.hom (canonical s i P D Q E hX).hom).toLinearMap =
      (mixed s i Q E).W n := by
  let e := canonical s i P D Q E hX
  have he := ((MHSCat.isIso_iff_bijective e.hom).mp (by infer_instance)).surjective
  exact ((MHSCat.hom e.hom).strictW n).trans (by rw [LinearMap.range_eq_top.mpr he, top_inf_eq]; rfl)

end StackMHS.PresentedStack
