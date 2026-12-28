module

public import StackMHS.Boundary.AtlasAction
public import StackMHS.Boundary.AtlasQuotientDuality

/-!
# Poincaré duality for finite actions with a normal crossings compactification

Apply the comparison to the actual invariant divisor of an equivariant
compactification, using only the action and the normal crossings condition.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Divisors
open StackMHS.Boundary

namespace StackMHS.Compactification.Action

variable {G : Type} [Group G] [Finite G] {U : SchFT ℂ}
    {X : Compactification U} {a : G →* End U} (r : X.Action a)
    (hD : IsNormalCrossingsDivisor X.ideal) [Smooth X.ambient.π]
    {d : ℕ} (hd : ∀ x : U.X, U.π.rdim x = d)
    {i m : ℤ} (h : i + m = 2 * (d : ℤ))

/-- Duality for the open quotient and its compactified pair. -/
def ncPoincare : (r.ncAtlas hD).ordinary i ≃ₗ[ℚ] Module.Dual ℚ ((r.ncAtlas hD).stackRelative m) :=
  letI : Smooth U.π := X.j.smooth_π
  (r.ncAtlas hD).quotientPoincare r hd h (r.ncLocalizedInteriorIso hD) (r.ncLocalizedPairIso hD)

/-- The Hodge structure on the dual carries the twist by −d. -/
def ncPoincareIso :
    (r.ncAtlas hD).ordinary i ≅
      MHSCat.of (((r.ncAtlas hD).stackRelative m).str.dual.twist (-(d : ℤ))) :=
  letI : Smooth U.π := X.j.smooth_π
  (r.ncAtlas hD).quotientPoincareIso r hd h (r.ncLocalizedInteriorIso hD) (r.ncLocalizedPairIso hD)

theorem ncPoincareIso_linear :
    (MHSCat.hom (r.ncPoincareIso hD hd h).hom).toLinearMap =
      (r.ncPoincare hD hd h).toLinearMap := rfl

variable (k : ℤ) (hk : -1 ≤ k) (hi : i + k + 1 = 2 * (d : ℤ))

/-- The map to reduced homology of the geometric boundary complex. -/
def ncBoundary (hi : i + k + 1 = 2 * (d : ℤ)) :
    (r.ncAtlas hD).ordinary i →ₗ[ℚ] reducedHomology (r.ncAtlas hD).boundary.chains k hk :=
  letI : Smooth U.π := X.j.smooth_π
  (r.ncAtlas hD).quotientBoundary r hd (r.ncLocalizedInteriorIso hD) (r.ncLocalizedPairIso hD) k hk hi

theorem ncBoundary_surjective : Function.Surjective (r.ncBoundary hD hd k hk hi) :=
  have : Smooth U.π := X.j.smooth_π
  (r.ncAtlas hD).quotientBoundary_surjective r hd
    (r.ncLocalizedInteriorIso hD) (r.ncLocalizedPairIso hD) k hk hi

theorem ncBoundary_ker : LinearMap.ker (r.ncBoundary hD hd k hk hi) =
    ((r.ncAtlas hD).ordinary i).str.W (2 * (d : ℤ) - 1) :=
  have : Smooth U.π := X.j.smooth_π
  (r.ncAtlas hD).quotientBoundary_ker r hd
    (r.ncLocalizedInteriorIso hD) (r.ncLocalizedPairIso hD) k hk hi

end StackMHS.Compactification.Action
