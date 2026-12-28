module

public import StackMHS.Duality.GermComparison
public import StackMHS.Hodge.SimplicialPair

/-!
# From the relative germ totalization to the actual relative Betti group

Take the ordinary change of cochains on the **whole** formal cone. This
retains the shift and sign conventions of the relative Hodge structure.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell

namespace StackMHS.Betti.GermSum

variable {C : Type*} [Category* C] (F : C ⥤ TopCat.{0})

def coneEquiv {X Y : Cell C} (f : X ⟶ Y) (a : ℤ) :
    (Cx.fiber (Cell.pull (diagram F) f)).H a ≃ₗ[ℚ] (Cell.cone f).HS F ℚ a :=
  (LinearEquiv.ofBijective ((Cell.cohConeIso (diagram F) f).hom.H a).toRatLinearMap
    (Cx.iso_qiso _ a)).symm.trans
    (LinearEquiv.ofBijective (((Cell.cone f).cohTrans (toGerms F)).H a).toRatLinearMap
      (total_qiso F _ a)).symm

variable {K : Type} [Field K] (s : K →+* ℂ) (X : SimplicialPair.Pair K)

/-- Stable relative Betti cohomology in the precise truncation used by
the mixed Hodge structures of simplicial pairs. -/
def pairEquiv (a : ℤ) :
    (Cx.fiber (Cell.pull (diagram (SFT.anFunctor (Sp.pt s)))
      (map (stableLevel 0 a) X.hom))).H a ≃ₗ[ℚ]
      (SimplicialPair.cohomology s a).obj (op X) :=
  coneEquiv (SFT.anFunctor (Sp.pt s)) _ a

end StackMHS.Betti.GermSum
