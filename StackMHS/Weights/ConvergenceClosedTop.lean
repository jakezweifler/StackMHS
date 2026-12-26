module

public import StackMHS.Weights.ConvergenceCechTop
public import StackMHS.Boundary.ClosedDescent

/-!
# High-weight equalizers for finite closed covers

Let U be the coproduct of a finite closed cover of X. In the upper two
weight grades of degree n, classes on U descend precisely when their
pullbacks to U ×ₓ U agree. The singular descent proof uses the finite
closed cover itself. No local sections, smoothness or projectivity
hypothesis is needed.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence StackMHS.Betti

namespace StackMHS.Weights.CechPower

variable {K : Type} [Field K] (s : K →+* ℂ)
  {Z : SchFT K} {ι : Type} [Finite ι] (D : Boundary.ClosedFamily Z ι)
  (n : ℕ) (w : ℤ) (hw : 2 * (n : ℤ) - 1 ≤ w)

/-- The equalizer is computed by the original map from the disjoint union. -/
def closedTopIsLimit : IsLimit (pullbackFork D.arrow.hom (singularGrade s n w)) :=
  topIsLimit s D.arrow n w hw (D.bijective_comparison (Sp.pt s) ℚ n)

include hw in
theorem closedTopLinear :
    Function.Injective ((schemePull s n D.arrow.hom).grWeightMap w) ∧
    Function.Exact ((schemePull s n D.arrow.hom).grWeightMap w)
      ((schemePull s n (pullback.snd D.arrow.hom D.arrow.hom)).grWeightMap w -
        (schemePull s n (pullback.fst D.arrow.hom D.arrow.hom)).grWeightMap w) :=
  topLinear s D.arrow n w hw (D.bijective_comparison (Sp.pt s) ℚ n)

include hw in
theorem closedTopExistsUnique (x : Filtered.Graded (schemeMHS s n D.arrow.left).W w)
    (hx : (schemePull s n (pullback.fst D.arrow.hom D.arrow.hom)).grWeightMap w x =
      (schemePull s n (pullback.snd D.arrow.hom D.arrow.hom)).grWeightMap w x) :
    ∃! y : Filtered.Graded (schemeMHS s n Z).W w,
      (schemePull s n D.arrow.hom).grWeightMap w y = x :=
  topExistsUnique s D.arrow n w hw (D.bijective_comparison (Sp.pt s) ℚ n) x hx

end StackMHS.Weights.CechPower
