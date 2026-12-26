module

public import StackMHS.Hodge.Groupoid
public import StackMHS.Hodge.SchemeFunctor
public import StackMHS.Weights.ConvergenceCellSimplicialTop

/-!
# The two highest weights of a groupoid presentation

For n ≥ 0 and w ≥ 2n − 1, the grade grᵂ_w Hⁿ of a scheme groupoid is the
equalizer of pullback along source and target on grᵂ_w Hⁿ of the schemes
of objects and arrows. This follows from the upper weight bounds on
simplicial cohomology. No smoothness or properness is needed.

The comparison uses singular cohomology of the actual objects and arrows.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Groupoids StackMHS.Betti StackMHS.Descent.Groupoid
open StackMHS.Weights.SimplicialTower
open scoped Simplicial

namespace StackMHS.GroupoidBetti

section Comparison

variable {C D : Type*} [Category* C] [Category* D]
    {F B : Cᵒᵖ ⥤ D} (e : F ≅ B) {X X' Y Y' : C}

/-- Compare a contravariant model with a naturally isomorphic one after
changing the object by an isomorphism. -/
def compareObj (p : X ≅ X') : F.obj (op X) ≅ B.obj (op X') :=
  e.app (op X) ≪≫ B.mapIso p.op.symm

theorem compareObj_natural (f : X ⟶ Y) (f' : X' ⟶ Y') (p : X ≅ X') (q : Y ≅ Y')
    (h : f ≫ q.hom = p.hom ≫ f') :
    F.map f.op ≫ (compareObj e p).hom = (compareObj e q).hom ≫ B.map f'.op := by
  have h' : p.inv ≫ f = f' ≫ q.inv := by
    rw [← cancel_mono q.hom, Category.assoc, h, Iso.inv_hom_id_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change F.map f.op ≫ e.hom.app (op X) ≫ B.map p.inv.op =
    (e.hom.app (op Y) ≫ B.map q.inv.op) ≫ B.map f'.op
  rw [← Category.assoc, e.hom.naturality, Category.assoc, Category.assoc, ← B.map_comp,
    ← B.map_comp, ← op_comp, ← op_comp, h']

end Comparison

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    (n : ℕ) (w : ℤ)

abbrev gradedScheme := schemeCohomology s n ⋙ MHSCat.grWeight w

abbrev sourcePull := (gradedScheme s n w).map (source G).op

abbrev targetPull := (gradedScheme s n w).map (target G).op

/-- Equality of the two pullbacks is taken in the category of MHS. -/
abbrev invariantGrade : MHSCat.{0} := equalizer (sourcePull s G n w) (targetPull s G n w)

def compareFaces :
    parallelPair (gradedFace s (Descent.Groupoid.nerve G) n w 0)
      (gradedFace s (Descent.Groupoid.nerve G) n w 1) ≅
        parallelPair (sourcePull s G n w) (targetPull s G n w) :=
  let e := Functor.isoWhiskerRight (singleNatIso s n) (MHSCat.grWeight w)
  parallelPairIso _ _ _ _ (compareObj e (objectsIso G)) (compareObj e (arrowsIso G))
    (compareObj_natural e _ _ _ _ (delta_source G))
    (compareObj_natural e _ _ _ _ (delta_target G))

/-- The groupoid equalizer formula for the top and next-to-top weights. -/
def topIso (hw : 2 * (n : ℤ) - 1 ≤ w) :
    (MHSCat.grWeight w).obj (cohomology s n G) ≅ invariantGrade s G n w :=
  topGrWeightIso s (Descent.Groupoid.nerve G) n w hw ≪≫
    HasLimit.isoOfNatIso (compareFaces s G n w)

/-- The equalizer inclusion agrees with restriction to the object scheme. -/
theorem topIso_ι (hw : 2 * (n : ℤ) - 1 ≤ w) :
    (topIso s G n w hw).hom ≫ equalizer.ι (sourcePull s G n w) (targetPull s G n w) =
      gradedEdge s (Descent.Groupoid.nerve G) n w ≫
        (compareObj (Functor.isoWhiskerRight (singleNatIso s n) (MHSCat.grWeight w))
          (objectsIso G)).hom := by
  have h := HasLimit.isoOfNatIso_hom_π (compareFaces s G n w) WalkingParallelPair.zero
  unfold topIso
  erw [Iso.trans_hom, Category.assoc]
  refine (congrArg ((topGrWeightIso s (Descent.Groupoid.nerve G) n w hw).hom ≫ ·) h).trans ?_
  exact topGrWeightIso_hom_ι_assoc s (Descent.Groupoid.nerve G) n w hw _

end StackMHS.GroupoidBetti
