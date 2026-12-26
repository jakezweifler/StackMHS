module

public import StackMHS.Descent.StackPresentation
public import StackMHS.Hodge.Presentation
public import StackMHS.Hodge.GroupoidTop
public import StackMHS.Hodge.GroupoidWeights

/-!
# Cohomology of a specified Stacks quotient presentation

Use the Stacks `GroupoidPresentation` of an actual based category on a
big fppf site, together with scheme representatives of its objects and
arrows. The resulting cohomology has a geometric rational mixed Hodge
structure. A specified change of presentation in the localization induces
a comparison. Constructing such a change from an arbitrary equivalence
of stacks remains a separate question.

The import of the Stacks quotient API is isolated here from the smaller
library of scheme groupoids.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open GroupoidInAlgebraicSpaces (SchemePresentation)
open StackMHS.Descent.StackPresentation

universe v w

namespace StackMHS.PresentedStack

variable {K : Type} [Field K] {B : BigFppfSite.{0}} {hS : B.Contains (Sp K)}
    {𝒳 : BasedCategory.{v,w} (BigFppfOver B (Sp K) hS)}
    (s : K →+* ℂ) (i : ℤ)
    (P : Stack.GroupoidPresentation B (Sp K) hS 𝒳)
    (Q : SchemePresentation P.groupoid)
    [IsSFT Q.objects.hom] [IsSFT Q.arrows.hom]

/-- The object of the localized category of presentations. -/
def model : Presentation.Localized (Sp K) :=
  (Presentation.project _).obj (Presentation.of Q.derealization)

/-- Mixed Hodge structure on the stable rational nerve cohomology. -/
abbrev mixed := GroupoidBetti.structureOnNerve s i Q.derealization

/-- The cohomology object of the chosen presentation, with its MHS. -/
def cohomology : MHSCat.{0} := (Presentation.localized s i).obj (op (model P Q))

theorem cohomology_eq : cohomology s i P Q = MHSCat.of (mixed s i P Q) := rfl

theorem weights :
    (mixed s i P Q).W (-1) = ⊥ ∧ (mixed s i P Q).W (2 * i) = ⊤ :=
  GroupoidBetti.weights s i Q.derealization

def zeroIso : cohomology s 0 P Q ≅ MHSCat.of
    (MHS.tateSpace (GroupoidBetti.invariants s Q.derealization) 0) :=
  GroupoidBetti.zeroIso s Q.derealization

def topIso (n : ℕ) (w : ℤ) (hw : 2 * (n : ℤ) - 1 ≤ w) :
    (MHSCat.grWeight w).obj (cohomology s n P Q) ≅
      GroupoidBetti.invariantGrade s Q.derealization n w :=
  GroupoidBetti.topIso s Q.derealization n w hw

/-- Smoothness of the source comes from the presentation itself. -/
def weightZero [Smooth Q.objects.hom] [IsQuasiProjective Q.objects.hom]
    [IsQuasiProjective Q.arrows.hom] (n : ℕ) :
    (GroupoidBetti.components s Q.derealization).homology n ≃ₗ[ℚ]
      (mixed s n P Q).W 0 := by
  let G := Q.derealization
  have : Smooth (Descent.Groupoid.objects G).π := inferInstanceAs (Smooth Q.objects.hom)
  have : Smooth (Descent.Groupoid.source G).hom := (smooth P Q).1
  have : IsQuasiProjective (Descent.Groupoid.objects G).π :=
    inferInstanceAs (IsQuasiProjective Q.objects.hom)
  have : IsQuasiProjective (Descent.Groupoid.arrows G).π :=
    inferInstanceAs (IsQuasiProjective Q.arrows.hom)
  exact GroupoidBetti.weightZero s G n

variable {P Q}
    {R : Stack.GroupoidPresentation B (Sp K) hS 𝒳}
    {T : SchemePresentation R.groupoid} [IsSFT T.objects.hom] [IsSFT T.arrows.hom]
    {L : Stack.GroupoidPresentation B (Sp K) hS 𝒳}
    {M : SchemePresentation L.groupoid} [IsSFT M.objects.hom] [IsSFT M.arrows.hom]

def compare (e : model P Q ≅ model R T) : cohomology s i R T ≅ cohomology s i P Q :=
  (Presentation.localized s i).mapIso e.op

theorem compare_trans (e : model P Q ≅ model R T) (d : model R T ≅ model L M) :
    compare s i (e ≪≫ d) = compare s i d ≪≫ compare s i e :=
  Iso.ext ((Presentation.localized s i).map_comp d.hom.op e.hom.op)

end StackMHS.PresentedStack
