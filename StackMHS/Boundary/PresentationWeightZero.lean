module

public import StackMHS.Boundary.AtlasWeightZero
public import StackMHS.Boundary.AtlasPresentation
public import StackMHS.Hodge.PresentationPair

/-!
# Normal crossings comparison on the localized relative functor

The closed restriction of the atlas gives a strict pair of presentations.
Its relative group is the value of the functor on the localization. Thus
the geometric comparison also maps into the cohomology of any specified
isomorphic presentation pair.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace StackMHS.Boundary.NCAtlas

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

abbrev localizedPair := (Presentation.Pair.project _).obj A.presentationPair

/-- Relative cohomology of the presented stack pair. -/
abbrev stackRelative (i : ℤ) :=
  (Presentation.Pair.localized (RingHom.id ℂ) i).obj (op A.localizedPair)

def relativeIso (i : ℤ) : A.relative i ≅ A.stackRelative i :=
  (Betti.SimplicialPair.cohomology (RingHom.id ℂ) i).mapIso A.presentationPairIso.op

variable [Smooth A.groupoid.objects.hom] (k : ℤ) (hk : -1 ≤ k)

/-- Boundary comparison on the actual localized presentation pair. -/
def stackWeightZeroEquiv :
    reducedCohomology A.boundary.chains k hk ≃ₗ[ℚ] (A.stackRelative (k+1)).str.W 0 :=
  (A.reducedWeightZeroEquiv k hk).trans
    (MHSCat.forget.mapIso ((MHSCat.weight 0).mapIso (A.relativeIso (k+1)))).toLinearEquiv

/-- Comparison transported along a specified change of presentation. -/
def comparePair {P : Presentation.Pair.Localized (Sp ℂ)} (e : P ≅ A.localizedPair) :
    reducedCohomology A.boundary.chains k hk ≃ₗ[ℚ]
      ((Presentation.Pair.localized (RingHom.id ℂ) (k+1)).obj (op P)).str.W 0 :=
  (A.stackWeightZeroEquiv k hk).trans (MHSCat.forget.mapIso ((MHSCat.weight 0).mapIso
    ((Presentation.Pair.localized (RingHom.id ℂ) (k+1)).mapIso e.op))).toLinearEquiv

def stackInjection :
    reducedCohomology A.boundary.chains k hk →ₗ[ℚ] A.stackRelative (k+1) :=
  ((A.stackRelative (k+1)).str.W 0).subtype.comp (A.stackWeightZeroEquiv k hk).toLinearMap

theorem stackInjection_injective : Function.Injective (A.stackInjection k hk) :=
  Subtype.val_injective.comp (A.stackWeightZeroEquiv k hk).injective

theorem range_stackInjection :
    LinearMap.range (A.stackInjection k hk) = (A.stackRelative (k+1)).str.W 0 := by
  rw [stackInjection, LinearMap.range_comp, LinearMap.range_eq_top.mpr
    (A.stackWeightZeroEquiv k hk).surjective, Submodule.map_top, Submodule.range_subtype]

theorem stackInjection_apply (x : reducedCohomology A.boundary.chains k hk) :
    A.stackInjection k hk x = MHSCat.hom (A.relativeIso (k+1)).hom (A.injection k hk x) := rfl

end StackMHS.Boundary.NCAtlas
