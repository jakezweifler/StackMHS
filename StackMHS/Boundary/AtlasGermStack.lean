module

public import StackMHS.Boundary.AtlasGermDuality
public import StackMHS.Boundary.AtlasInteriorRelative
public import StackMHS.Geometry.ProperOrbitAtlas

/-!
# Poincaré duality and the boundary map for a smooth proper DM pair

Use properness of the ambient quotient stack to prove joint properness
and compactness of the orbit space. The source and target of the
presentation are allowed to be nonproper. The ordinary group is the
cohomology functor of the open quotient on the big fppf site. The
relative group is the localized relative cohomology of the given pair.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Descent.Groupoid

universe w

namespace StackMHS.Boundary.NCAtlas

local notation "s" => RingHom.id ℂ

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    [Smooth A.groupoid.objects.hom] {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack))
    {d : ℕ} (hd : ∀ x, A.groupoid.objects.hom.rdim x = d)
    {i m n : ℤ} (e : i + m = 2 * (d : ℤ))

def stackCup (h : i + m = n) :
    SFTStack.H s i (A.interiorStack.{w} hS) →ₗ[ℚ] A.stackRelative m →ₗ[ℚ] A.stackRelative n :=
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  (A.germCup h).comp (MHSCat.hom (A.interiorCohomology.{w} s i hS).hom).toLinearMap

def stackIntegral : Module.Dual ℚ (A.stackRelative (2*d)) :=
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  A.germIntegral hd

/-- Pair an ordinary class of the open quotient with a relative class. -/
def stackPairing (e : i + m = 2 * (d : ℤ)) :
    SFTStack.H s i (A.interiorStack.{w} hS) →ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  (A.stackCup hS hp e).compr₂ (A.stackIntegral hS hp hd)

theorem stackPairing_apply (x : SFTStack.H s i (A.interiorStack.{w} hS)) (y : A.stackRelative m) :
    A.stackPairing hS hp hd e x y = A.stackIntegral hS hp hd (A.stackCup hS hp e x y) := rfl

theorem stackPairing_perfect : (A.stackPairing hS hp hd e).IsPerfPair := by
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  exact LinearMap.IsPerfPair.of_bijective _
    ((A.germPairing_bijective hd e).comp
      (MHSCat.forget.mapIso (A.interiorCohomology.{w} s i hS)).toLinearEquiv.bijective)

def stackPoincare :
    SFTStack.H s i (A.interiorStack.{w} hS) ≃ₗ[ℚ] Module.Dual ℚ (A.stackRelative m) :=
  have := A.stackPairing_perfect hS hp hd e
  LinearEquiv.ofBijective (A.stackPairing hS hp hd e) (LinearMap.IsPerfPair.bijective_left _)

variable (k : ℤ) (hk : -1 ≤ k) (hi : i + k + 1 = 2 * (d : ℤ))

def stackBoundary (hi : i + k + 1 = 2 * (d : ℤ)) :
    SFTStack.H s i (A.interiorStack.{w} hS) →ₗ[ℚ] reducedHomology A.boundary.chains k hk :=
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  (A.germBoundary hd k hk hi).comp (MHSCat.hom (A.interiorCohomology.{w} s i hS).hom).toLinearMap

set_option maxRecDepth 4096 in
theorem stackBoundary_surjective :
    Function.Surjective (A.stackBoundary hS hp hd k hk hi) := by
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  exact (A.germBoundary_surjective hd k hk hi).comp
    (MHSCat.forget.mapIso (A.interiorCohomology.{w} s i hS)).toLinearEquiv.surjective

set_option maxRecDepth 4096 in
theorem stackBoundary_eval (x : SFTStack.H s i (A.interiorStack.{w} hS))
    (z : reducedCohomology A.boundary.chains k hk) :
    homologyToDual A.boundary.chains (augmentedDegree k hk)
      (A.stackBoundary hS hp hd k hk hi x) z =
      A.stackPairing hS hp hd ((add_assoc i k 1).symm.trans hi) x (A.stackInjection k hk z) := by
  have := (A.properOrbit hS hp).1
  have := (A.properOrbit hS hp).2
  exact A.germBoundary_eval hd k hk hi _ z

end StackMHS.Boundary.NCAtlas
