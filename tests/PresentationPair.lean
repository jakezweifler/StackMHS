module

import StackMHS.Hodge.PresentationPair

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {A B C : Presentation.Pair (Sp K)} (u : C ⟶ A) (v : C ⟶ B)
    (ul : Presentation.refinements _ u.left) (ur : Presentation.refinements _ u.right)
    (vl : Presentation.refinements _ v.left) (vr : Presentation.refinements _ v.right)

open Presentation.Pair

include ul ur vl vr in
/-- Relative classes compare uniquely by their restrictions to a
common refined presentation of both ends. -/
theorem span_unique (x : cohomology s i B) :
    ∃! y : cohomology s i A, MHSCat.hom ((relative s i).map u.op) y =
      MHSCat.hom ((relative s i).map v.op) x := by
  have h := of_refinements u ul ur
  have k := of_refinements v vl vr
  refine ⟨MHSCat.hom (Presentation.Pair.compare s i (zigzag u v h k)).hom x, ?_, ?_⟩
  · exact congrArg (fun f => MHSCat.hom f x) (compare_zigzag s i u v h k)
  · intro y hy
    apply ((MHSCat.isIso_iff_bijective _).mp (relative_isIso s i u h)).1
    exact hy.trans (congrArg (fun f => MHSCat.hom f x) (compare_zigzag s i u v h k)).symm

#print axioms Presentation.nerveFunctor
#print axioms changes_iff
#print axioms toArrows_fac
#print axioms absolute_isIso
#print axioms relative_isIso
#print axioms inverts
#print axioms localizedOp_fac
#print axioms localizedOp_unique
#print axioms pullback_project
#print axioms compare_trans
#print axioms compare_zigzag
#print axioms span_unique
