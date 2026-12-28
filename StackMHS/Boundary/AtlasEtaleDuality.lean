module

public import StackMHS.Duality.ReynoldsPairing
public import StackMHS.Duality.RelativeReynolds
public import StackMHS.Duality.RetractPairing
public import StackMHS.Hodge.FiniteTransferGroupoidInt
public import StackMHS.Boundary.AtlasDuality

/-!
# Poincaré duality via a proper étale presentation

Assume that the chart is smooth proper of pure dimension d and the source
is proper (hence finite étale). The two cohomologies are retracts of their
scheme counterparts, with adjoint projectors. Restrict the perfect pairing
to get duality in rational mixed Hodge structures.

The trace here is the trace on the chosen chart. We do not assert that its
normalization is independent of the chart. No group action, fixed degree
of the source, or global ordering of the branches is assumed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Betti StackMHS.Descent.Groupoid StackMHS.GroupoidBetti
open scoped TensorProduct StackMHS.Betti

namespace StackMHS.Boundary.NCAtlas

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (s : K →+* ℂ)

def etalePairIso (m : ℤ) :
    (SimplicialPair.cohomology s m).obj (op A.pair) ≅
      Presentation.Pair.cohomology s m A.presentationPair :=
  (SimplicialPair.cohomology s m).mapIso A.presentationPairIso.op

def pairToChart (m : ℤ) :
    Presentation.Pair.cohomology s m A.presentationPair ⟶
      (relativeFunctor s m).obj (op (Arrow.mk A.chartInclusion)) :=
  (A.etalePairIso s m).inv ≫
    A.chartRestriction s m

variable [IsProper (source A.groupoid).hom]

def chartToPair (m : ℤ) :
    (relativeFunctor s m).obj (op (Arrow.mk A.chartInclusion)) ⟶
      Presentation.Pair.cohomology s m A.presentationPair :=
  A.chartRetraction s m ≫
    (A.etalePairIso s m).hom

@[reassoc] theorem pairToChart_leftInverse (m : ℤ) :
    A.pairToChart s m ≫ A.chartToPair s m = 𝟙 _ := by
  rw [pairToChart, chartToPair, Category.assoc, ← Category.assoc (A.chartRestriction s m),
    chartRestriction_retraction, Category.id_comp, Iso.inv_hom_id]

@[reassoc] theorem chartToPair_projector (m : ℤ) :
    A.chartToPair s m ≫ A.pairToChart s m = A.chartReynolds s m := by
  rw [pairToChart, chartToPair, Category.assoc, Iso.hom_inv_id_assoc,
    chartRetraction_restriction]

variable [Smooth A.groupoid.objects.hom] [IsProper A.groupoid.objects.hom]
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {i m : ℤ} (h : i + m = 2 * (d : ℤ))

def chartTrace :
    MHS.Hom (((schemeCohomology s i).obj (op (objects A.interior.groupoid))).str.tensor
      ((relativeFunctor s m).obj (op (Arrow.mk A.chartInclusion))).str) (MHS.tate (-(d : ℤ))) :=
  relativePoincareMHS s (A.chartPD hd) h

/-- The pairing is computed by pulling both entries back to the proper chart. -/
def etaleTrace :
    MHS.Hom ((cohomology s i A.interior.groupoid).str.tensor
      (Presentation.Pair.cohomology s m A.presentationPair).str) (MHS.tate (-(d : ℤ))) :=
  (A.chartTrace s hd h).comp
    ((MHSCat.hom (objectRestrictionInt s A.interior.groupoid i)).tensor
      (MHSCat.hom (A.pairToChart s m)))

theorem etaleTrace_perfect :
    (TensorProduct.curry (A.etaleTrace s hd h).toLinearMap).IsPerfPair := by
  refine MHSCat.perfect_on_retracts (A.chartTrace s hd h)
    (objectRestrictionInt s A.interior.groupoid i) (objectRetractionInt s A.interior.groupoid i)
    (A.pairToChart s m) (A.chartToPair s m) (objectRestrictionInt_retraction s _ i)
    (A.pairToChart_leftInverse s m) ?_ (relativePoincareMHS_perfect s (A.chartPD hd) h)
  intro x y
  rw [objectRetractionInt_restriction, A.chartToPair_projector]
  unfold chartTrace
  erw [relativePoincareMHS_apply, relativePoincareMHS_apply]
  exact A.dualPair_reynolds s h hd x y

/-- Rational duality in complementary integer degrees. -/
def etalePoincare :
    cohomology s i A.interior.groupoid ≃ₗ[ℚ]
      Module.Dual ℚ (Presentation.Pair.cohomology s m A.presentationPair) :=
  letI := A.etaleTrace_perfect s hd h
  LinearEquiv.ofBijective (TensorProduct.curry (A.etaleTrace s hd h).toLinearMap)
    (LinearMap.IsPerfPair.bijective_left _)

/-- The rational isomorphism with its full mixed Hodge structure. -/
def etalePoincareIso :
    cohomology s i A.interior.groupoid ≅
      MHSCat.of ((Presentation.Pair.cohomology s m A.presentationPair).str.dual.twist (-(d : ℤ))) where
  hom := (A.etaleTrace s hd h).curryTate
  inv := (A.etaleTrace s hd h).curryTateInv (A.etaleTrace_perfect s hd h)
  hom_inv_id := MHS.Hom.curryTateInv_comp _ _
  inv_hom_id := MHS.Hom.curryTate_comp _ _

theorem etalePoincareIso_linear :
    (MHSCat.hom (A.etalePoincareIso s hd h).hom).toLinearMap =
      (A.etalePoincare s hd h).toLinearMap := rfl

end StackMHS.Boundary.NCAtlas
