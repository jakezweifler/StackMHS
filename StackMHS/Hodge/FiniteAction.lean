module

public import StackMHS.Geometry.ActionComparison
public import StackMHS.Hodge.ActionNatural
public import StackMHS.Hodge.Presentation

/-!
# Mixed Hodge structures on the Stacks finite action groupoid

Cohomology of the nerve in Stacks agrees with the fixed substructure
of ordinary cohomology. The same computation holds for any scheme
groupoid identified with this one in the localization of presentations.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.GroupoidBetti

namespace StackMHS.FiniteAction

variable {K : Type} [Field K] {G : Type} [Group G] [Finite G] (s : K →+* ℂ)
    (i : ℤ) {X : SchFT K} (a : G →* End X)

/-- Reindex composable strings by their normalized homogeneous coordinates. -/
def cohomologyIso :
    cohomology s i (groupoid a) ≅ MHSCat.of (simplicialMHS s i (ActionNerve.nerve a)) :=
  (simplicialFunctor s i).mapIso (nerveIso a).op

/-- The fixed sub-MHS computes all degrees of the Stacks groupoid nerve. -/
def invariantsIso :
    cohomology s i (groupoid a) ≅ MHSCat.of (singularInvariants s i a) :=
  cohomologyIso s i a ≪≫ ActionNerve.quotientIso s i a

/-- The linear comparison is pullback along the simplicial identification
followed by descent to the invariant part. -/
theorem invariantsIso_apply (x : cohomology s i (groupoid a)) :
    MHSCat.hom (invariantsIso s i a).hom x =
      ActionNerve.toInvariants s i a (simplicialPull s i (nerveIso a).hom x) := rfl

variable {P Q : Presentation (Sp K)}

/-- Transport the computation through a change of groupoid presentation. -/
def viaPresentation (e : (Presentation.project _).obj (presentation a) ≅
    (Presentation.project _).obj P) :
    cohomology s i P.groupoid ≅ MHSCat.of (singularInvariants s i a) :=
  Presentation.compare s i e ≪≫ invariantsIso s i a

theorem viaPresentation_trans (e : (Presentation.project _).obj (presentation a) ≅
    (Presentation.project _).obj P) (d : (Presentation.project _).obj P ≅
    (Presentation.project _).obj Q) :
    viaPresentation s i a (e ≪≫ d) = Presentation.compare s i d ≪≫ viaPresentation s i a e := by
  unfold viaPresentation
  rw [Presentation.compare_trans]
  exact Iso.trans_assoc (Presentation.compare s i d) (Presentation.compare s i e) (invariantsIso s i a)

end StackMHS.FiniteAction
