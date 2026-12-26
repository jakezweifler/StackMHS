/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Proofs/GeometricPeriodFields.lean, lines 502–505.
Select the singular–sheaf comparison step, then expose the resulting linear isomorphism.
-/
module

public import StackMHS.Betti.Finiteness
public import StackMHS.Betti.Singular.Wrapper
public import StackMHS.Geometry.Deep.Artin.BET
public import StackMHS.Betti.Singular.ZigOps
import StackMHS.Geometry.Deep.Artin.BettiProof

/-!
# Singular and sheaf Betti cohomology

The two arrows to the intermediate cohomology group are bijective by regularity
of the complex points of an SFT scheme and induction on the finite cell.
This gives a comparison over any ring of coefficients. We include its behavior
on pullbacks and the boundary of a cone.
-/

public theorem OAI.NumberTheory.Transcendence.ZigComparison.assembled :
    OAI.NumberTheory.Transcendence.ZigComparison :=
  @OAI.NumberTheory.Transcendence.ZigComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)

@[expose] public noncomputable section

attribute [instance] OAI.NumberTheory.Transcendence.ZigComparison.assembled

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

variable {S : Scheme.{0}} (X : Cell (SFT S)) (s : S.pt ℂ) (R : Type) [Ring R] (i : ℤ)

/-- Betti cohomology via derived global sections of the constant sheaf. -/
def sheafEquiv : X.HB s R i ≃ₗ[R] X.HSh (SFT.anFunctor s) R i where
  __ := (ZigComparison.zigs X s R i).equiv
  map_smul' := X.betSh_smul (SFT.anFunctor s) R i

@[simp] theorem sheafEquiv_apply (x : X.HB s R i) :
    sheafEquiv X s R i x = X.betSh (SFT.anFunctor s) R i x := rfl

@[simp] theorem sheafEquiv_symm_apply (x : X.HSh (SFT.anFunctor s) R i) :
    (sheafEquiv X s R i).symm x = X.shBet (SFT.anFunctor s) R i x := rfl

variable {X} {Y : Cell (SFT S)}

theorem sheafEquiv_pullB (f : X ⟶ Y) (x : Y.HB s R i) :
    sheafEquiv X s R i (Cell.pullB s R i f x) =
      (((topSites.pre (SFT.anFunctor s)).constants R).hpull f i (sheafEquiv Y s R i x)) :=
  ((ZigComparison.zigs X s R i).betSh_eq ..).mpr
    (((ZigComparison.zigs Y s R i).zig_betSh x).pull f)

theorem sheafEquiv_δB (f : X ⟶ Y) {j : ℤ} (h : i + 1 = j) (x : X.HB s R i) :
    sheafEquiv (Cell.cone f) s R j (Cell.δB s R f h x) =
      Cell.coneδ ((SFT.anFunctor s).op ⋙ OAI.NumberTheory.Transcendence.Betti.sheafTheory R)
        f h (sheafEquiv X s R i x) :=
  ((ZigComparison.zigs (Cell.cone f) s R j).betSh_eq ..).mpr
    (((ZigComparison.zigs X s R i).zig_betSh x).delta f h)

end StackMHS.Betti
