module

public import StackMHS.Weights.ConvergenceClosedTop
public import StackMHS.Weights.ConvergenceCechOne
public import StackMHS.Geometry.SmoothCoproduct

/-!
# Weight-zero H¹ from a finite closed cover

For a finite closed cover by smooth quasi-projective schemes, W₀ of
the first cohomology of the union is the first cohomology of the ordinary
component complex. In degree one no smoothness hypothesis is needed on
the intersections, which can be singular and nonreduced.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti HomologicalComplex
open scoped StackMHS.Betti

namespace StackMHS.Weights.CechPower

variable {K : Type} [Field K] (s : K →+* ℂ)
  {Z Z' : SchFT K} {ι ι' : Type} [Finite ι] [Finite ι']
  (D : Boundary.ClosedFamily Z ι) (E : Boundary.ClosedFamily Z' ι')

/-- No regularity assumption on the pieces is needed to compute the kernel. -/
def closedOneKernelEquiv :
    (cochains s D.arrow).homology 1 ≃ₗ[ℚ] LinearMap.ker (pullH ℚ (D.arrow.hom.an (Sp.pt s)) 1) :=
  oneKernelEquiv s D.arrow (D.bijective_comparison (Sp.pt s) ℚ 1)

theorem closedOneKernelEquiv_naturality (f : D.arrow ⟶ E.arrow)
    (x : (cochains s E.arrow).homology 1) :
    (closedOneKernelEquiv s D (homologyMap (pull s D.arrow E.arrow f) 1 x)).val =
      pullH ℚ (f.right.an (Sp.pt s)) 1 (closedOneKernelEquiv s E x).val :=
  oneKernelEquiv_naturality s D.arrow E.arrow _ _ f x

variable [∀ i, Smooth (D.piece i).π] [∀ i, IsQuasiProjective (D.piece i).π]

theorem closed_ker_one :
    LinearMap.ker (pullH ℚ (D.arrow.hom.an (Sp.pt s)) 1) = (schemeMHS s 1 Z).W 0 :=
  have : Smooth D.arrow.left.π := SFTSum.smooth D.piece
  have : IsQuasiProjective D.arrow.left.π := SFTSum.quasiProjective D.piece
  ker_one s D.arrow (D.bijective_comparison (Sp.pt s) ℚ 1)

/-- No components of intersections need to be chosen. -/
def closedOneWeightZeroEquiv :
    (cochains s D.arrow).homology 1 ≃ₗ[ℚ] (schemeMHS s 1 Z).W 0 :=
  (closedOneKernelEquiv s D).trans (LinearEquiv.ofEq _ _ (closed_ker_one s D))

theorem closedOneWeightZeroEquiv_naturality
    [∀ i, Smooth (E.piece i).π] [∀ i, IsQuasiProjective (E.piece i).π]
    (f : D.arrow ⟶ E.arrow) (x : (cochains s E.arrow).homology 1) :
    closedOneWeightZeroEquiv s D (homologyMap (pull s D.arrow E.arrow f) 1 x) =
      (schemePull s 1 f.right).weightMap 0 (closedOneWeightZeroEquiv s E x) :=
  Subtype.ext (closedOneKernelEquiv_naturality s D E f x)

/-- Exactness of the first two pullbacks on ungraded H¹. -/
theorem closed_one_exact : (matchingComplex D.arrow.hom (schemeCohomology s 1)).Exact :=
  have : Smooth D.arrow.left.π := SFTSum.smooth D.piece
  have : IsQuasiProjective D.arrow.left.π := SFTSum.quasiProjective D.piece
  one_exact s D.arrow (D.bijective_comparison (Sp.pt s) ℚ 1)

/-- If the union is also smooth quasi-projective, the matching class is unique. -/
def closedOneIsLimit [Smooth Z.π] [IsQuasiProjective Z.π] :
    IsLimit (pullbackFork D.arrow.hom (schemeCohomology s 1)) :=
  have : Smooth D.arrow.left.π := SFTSum.smooth D.piece
  have : IsQuasiProjective D.arrow.left.π := SFTSum.quasiProjective D.piece
  have : Smooth D.arrow.right.π := ‹Smooth Z.π›
  have : IsQuasiProjective D.arrow.right.π := ‹IsQuasiProjective Z.π›
  oneIsLimit s D.arrow (D.bijective_comparison (Sp.pt s) ℚ 1)

end StackMHS.Weights.CechPower
