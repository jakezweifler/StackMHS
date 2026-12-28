/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Log/BettiPairing.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Geometry.Log.Pairing
public import StackMHS.Betti.Singular.ZigCup

/-!
# Comparison from Betti sheaf theory respects cup products
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open DiffSpace

attribute [local irreducible]
  sections derived into cup sectionCup sectionOne
  Scalar.singleSection Scalar.augment
attribute [local irreducible]
  CxSh.sectionCx CxSh.Arrow.onSection CxSh.Pairing.onSection
  CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.intoRsections CxSh.Pairing.onCochains

namespace Analytic.PlotCat

def holCup : Cx.PairingF holDR holDR holDR :=
  cup.eval holSpaces

lemma holCup_bilinear : holCup.Bilinear ℂ :=
  cup.eval_bilinear holScalars

lemma holCup_augment :
    (Betti.theoryViaCup (forgetTop _) AddMonoidHom.mul).Maps holCup
      holAugment holAugment holAugment :=
  holScalars.cup_augment

end Analytic.PlotCat

open Analytic

attribute [local irreducible]
  PlotCat.holSpace PlotCat.Hom.holSpace PlotCat.holScalar
  PlotCat.holAugment Betti.Test.theoryCup

namespace Geo

variable {K : Type} [CommRing K] (σ : K →+* ℂ)

lemma HolCup_eq :
    HolCup σ = PlotCat.holCup.whisker (SFT.anPlotFunctor (Sp.pt σ)).op := rfl

lemma HolCup_toHol :
    (Betti.theoryViaCup (SFT.anFunctor (Sp.pt σ)) AddMonoidHom.mul).Maps (HolCup σ)
      (toHol σ) (toHol σ) (toHol σ) :=
  fun X => PlotCat.holCup_augment ((SFT.anPlotFunctor (Sp.pt σ)).op.obj X)

end Geo
end OAI.NumberTheory.Transcendence
