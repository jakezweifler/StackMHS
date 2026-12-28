module

public import StackMHS.Boundary.AtlasActionDuality
public import StackMHS.Hodge.QuotientSupports

/-!
# Duality on the actual quotient of the open scheme

Use the fppf quotient [U/G] as the ordinary side of the duality. The
relative side uses its equivariant compactification, with the reduced
normal crossings divisor and no extra choice of a labelled cover.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Divisors
open StackMHS.Boundary StackMHS.SFTStack

universe w

namespace StackMHS.Compactification.Action

variable {G : Type} [Group G] [Finite G] {U : SchFT ℂ}
    {X : Compactification U} {a : G →* End U} (r : X.Action a)
    (hD : IsNormalCrossingsDivisor X.ideal)
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))

local notation "s" => RingHom.id ℂ

/-- The quotient on the original open chart, compared to the complement. -/
def ncOpenCohomology (i : ℤ) :
    H s i (FiniteAction.stack.{w} hS
      (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact U.π hS) a) ≅
    (r.ncAtlas hD).ordinary i :=
  FiniteAction.stackGroupoid.{w} s i hS _ a ≪≫
    (Presentation.compare s i (r.ncLocalizedInteriorIso hD)).symm

variable [Smooth X.ambient.π] {d : ℕ} (hd : ∀ x : U.X, U.π.rdim x = d)
    {i m : ℤ} (h : i + m = 2 * (d : ℤ))

/-- The rational duality on the ordinary stack functor. -/
def ncStackPoincare :
    H s i (FiniteAction.stack.{w} hS
      (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact U.π hS) a) ≃ₗ[ℚ]
      Module.Dual ℚ ((r.ncAtlas hD).stackRelative m) :=
  (MHSCat.forget.mapIso (r.ncOpenCohomology.{w} hD hS i)).toLinearEquiv.trans
    (r.ncPoincare hD hd h)

def ncStackPoincareIso :
    H s i (FiniteAction.stack.{w} hS
      (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact U.π hS) a) ≅
      MHSCat.of (((r.ncAtlas hD).stackRelative m).str.dual.twist (-(d : ℤ))) :=
  r.ncOpenCohomology.{w} hD hS i ≪≫ r.ncPoincareIso hD hd h

theorem ncStackPoincareIso_linear :
    (MHSCat.hom (r.ncStackPoincareIso.{w} hD hS hd h).hom).toLinearMap =
      (r.ncStackPoincare.{w} hD hS hd h).toLinearMap := rfl

variable (k : ℤ) (hk : -1 ≤ k) (hi : i + k + 1 = 2 * (d : ℤ))

def ncStackBoundary (hi : i + k + 1 = 2 * (d : ℤ)) :
    H s i (FiniteAction.stack.{w} hS
      (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact U.π hS) a) →ₗ[ℚ]
      reducedHomology (r.ncAtlas hD).boundary.chains k hk :=
  (r.ncBoundary hD hd k hk hi).comp
    (MHSCat.hom (r.ncOpenCohomology.{w} hD hS i).hom).toLinearMap

theorem ncStackBoundary_surjective :
    Function.Surjective (r.ncStackBoundary.{w} hD hS hd k hk hi) :=
  (r.ncBoundary_surjective hD hd k hk hi).comp
    (MHSCat.forget.mapIso (r.ncOpenCohomology.{w} hD hS i)).toLinearEquiv.surjective

end StackMHS.Compactification.Action
