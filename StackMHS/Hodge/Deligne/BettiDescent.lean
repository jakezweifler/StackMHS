/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Deligne/BettiDescent.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Scope the concrete-instance linter to allow conditional proof steps.
-/
module

public import StackMHS.Hodge.Deligne.Period
public import StackMHS.Hodge.Deligne.Descent
public import StackMHS.Betti.Singular.MV
public import StackMHS.Betti.Singular.AnRegular
import StackMHS.Betti.Singular.Comparison

/-!
# Betti descent

Via the zigzag from singular cochains.
-/

-- Conditional interfaces receive their instances in separate assembly proofs.
set_option linter.concreteInstances false

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Geo

open Deligne Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (A : Type) [AddCommGroup A]

lemma bounded_anGod : Cx.BoundedBelowF (anGod s A) :=
  ⟨0, fun _ => CxSh.IsGE.Rsections (fun _ => Cx.single.isGE)⟩

variable [AnRegular] [BettiExcision]

lemma mv_anGod : MV (anGod s A) := by
  have reg (X : SchFT K) := X.bettiRegular (Sp.pt s)
  have zag : ((constToMiddle A).whisker (SFT.anFunctor (Sp.pt s)).op).Qiso :=
    fun _ => (reg _).qiso_constToMiddle
  have zig : ((toMiddle A).whisker (SFT.anFunctor (Sp.pt s)).op).Qiso :=
    fun _ => (reg _).qiso_toMiddle
  exact (MV.iff_qiso zag).mpr ((MV.iff_qiso zig).mp (mv_an (Sp.pt s) A))

lemma qiso_fullUnit_anGod [RatioBlowup] [ValDensity] :
    (fullUnit (anGod s A)).Qiso :=
  letI : CharZero K := s.charZero
  (mv_anGod s A).qiso_fullUnit (bounded_anGod s A)

end OAI.NumberTheory.Transcendence.Geo
