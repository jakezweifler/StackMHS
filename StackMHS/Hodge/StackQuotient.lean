module

public import StackMHS.Hodge.StackFunctor
public import StackMHS.Geometry.StackQuotient
public import StackMHS.Weights.FiniteTransferGroupoid

/-!
# Mixed Hodge structures on quotient stacks

The MHS of the actual fppf quotient of a smooth SFT groupoid is
computed by its simplicial nerve. In particular a proper étale source
reduces all degrees to an equalizer. This gives purity for quotients
with smooth projective objects, including finite group actions.
No freeness or projectivity of the quotient itself is required.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid StackMHS.GroupoidBetti
open scoped StackMHS.Descent.StackPresentation

universe w

namespace StackMHS.SFTStack

variable {K : Type} [Field K] {B : BigFppfSite.{0}}
    (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))
    {G : GroupoidScheme (Sp K)} (hU : B.Contains G.objects.left)
    (hR : B.Contains G.arrows.left)
    [Smooth G.source.left] [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- Compute using the groupoid that defines this stack. -/
def quotientCohomology :
    H s i (quotient.{w} hS hU hR) ≅ cohomology s i G :=
  (Presentation.localized s i).mapIso (quotientIso.{w} hS hU hR).op

/-- Pullback to the canonical scheme of objects. -/
def restrictQuotient (n : ℕ) :
    H s n (quotient.{w} hS hU hR) ⟶ (schemeCohomology s n).obj (op (objects G)) :=
  (quotientCohomology.{w} s n hS hU hR).hom ≫ objectRestriction s G n

/-- Both of the two highest grades are already computed on objects and arrows. -/
def quotientTop (n : ℕ) (r : ℤ) (hr : 2 * (n : ℤ) - 1 ≤ r) :
    (MHSCat.grWeight r).obj (H s n (quotient.{w} hS hU hR)) ≅ invariantGrade s G n r :=
  (MHSCat.grWeight r).mapIso (quotientCohomology s n hS hU hR) ≪≫ topIso s G n r hr

/-- For proper objects and proper source this applies already at weight n. -/
def quotientProperTop [IsProper G.objects.hom] [IsProper G.source.left] (n : ℕ) :
    (MHSCat.grWeight n).obj (H s n (quotient.{w} hS hU hR)) ≅ invariantGrade s G n n := by
  have : IsProper (objects G).π := inferInstanceAs (IsProper G.objects.hom)
  have : IsProper (source G).hom := inferInstanceAs (IsProper G.source.left)
  exact (MHSCat.grWeight n).mapIso (quotientCohomology s n hS hU hR) ≪≫ properTopIso s G n

section FiniteEtale

variable [IsProper G.source.left] [Etale G.source.left] (n : ℕ)

/-- The MHS is the equalizer of source and target pullback in every nonnegative degree. -/
def quotientEqualizer : H s n (quotient.{w} hS hU hR) ≅ invariantObject s G n := by
  have : IsProper (source G).hom := inferInstanceAs (IsProper G.source.left)
  have : Etale (source G).hom := inferInstanceAs (Etale G.source.left)
  exact quotientCohomology s n hS hU hR ≪≫ finiteEtaleIso s G n

theorem quotientEqualizer_ι :
    (quotientEqualizer.{w} s hS hU hR n).hom ≫ CategoryTheory.Limits.equalizer.ι _ _ =
      restrictQuotient.{w} s hS hU hR n := by
  have : IsProper (source G).hom := inferInstanceAs (IsProper G.source.left)
  have : Etale (source G).hom := inferInstanceAs (Etale G.source.left)
  unfold quotientEqualizer restrictQuotient
  rw [Iso.trans_hom, Category.assoc, finiteEtaleIso_ι]

theorem restrictQuotient_mono : Mono (restrictQuotient.{w} s hS hU hR n) := by
  rw [← quotientEqualizer_ι]
  infer_instance

theorem quotient_pure {r : ℤ}
    (hp : ((schemeCohomology s n).obj (op (objects G))).str.IsPure r) :
    (H s n (quotient.{w} hS hU hR)).str.IsPure r := by
  have := restrictQuotient_mono.{w} s hS hU hR n
  exact MHSCat.isPure_of_mono (restrictQuotient s hS hU hR n) hp

/-- Purity for smooth projective objects and proper étale source. -/
theorem quotient_smooth_projective [Smooth G.objects.hom] [IsProjective G.objects.hom] :
    (H s n (quotient.{w} hS hU hR)).str.IsPure n := by
  have : Smooth (objects G).π := inferInstanceAs (Smooth G.objects.hom)
  have : IsProjective (objects G).π := inferInstanceAs (IsProjective G.objects.hom)
  exact quotient_pure s hS hU hR n (scheme_pure s n (objects G))

end FiniteEtale

end StackMHS.SFTStack
