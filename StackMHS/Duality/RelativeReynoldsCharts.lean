module

public import StackMHS.Boundary.AtlasNerve

/-!
# The two morphisms of pairs on a normal crossings atlas

Use the pulled-back closed subscheme on the overlap for both source and
target. Invariance of the ideal supplies the identification on the
target side. Both squares are cartesian over the chart.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory StackMHS.Descent.Groupoid

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

abbrev chartInclusion := (objects A.groupoid).closedImm A.divisor

abbrev overlapInclusion := (arrows A.groupoid).closedImm A.overlapDivisor

/-- A scheme map preserving the chosen ideals, restricted to both pairs. -/
def chartMap {X Y : SchFT K} {D : X.X.IdealSheafData} {E : Y.X.IdealSheafData}
    (f : X ⟶ Y) (e : D = E.comap f.hom) :
    Arrow.mk (X.closedImm D) ⟶ Arrow.mk (Y.closedImm E) :=
  Arrow.homMk' (⟨liftClosed f.hom E e, by
    change liftClosed f.hom E e ≫ E.subschemeι ≫ Y.π = D.subschemeι ≫ X.π
    rw [liftClosed_ι_assoc, f.over]⟩ : X.closedSub D ⟶ Y.closedSub E)
    f (SFT.Hom.ext (liftClosed_ι f.hom E e))

def chartSource : Arrow.mk A.overlapInclusion ⟶ Arrow.mk A.chartInclusion :=
  chartMap (source A.groupoid) rfl

def chartTarget : Arrow.mk A.overlapInclusion ⟶ Arrow.mk A.chartInclusion :=
  chartMap (target A.groupoid) A.invariant.symm

theorem chartSource_square :
    IsPullback A.overlapInclusion A.chartSource.left (source A.groupoid) A.chartInclusion :=
  SFT.isPullback_of_hom (liftClosed_square _ _ rfl)

theorem chartTarget_square :
    IsPullback A.overlapInclusion A.chartTarget.left (target A.groupoid) A.chartInclusion :=
  SFT.isPullback_of_hom (liftClosed_square _ _ A.invariant.symm)

end StackMHS.Boundary.NCAtlas
