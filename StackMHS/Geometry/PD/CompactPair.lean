/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/PD/CompactPair.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Keep assembly hypotheses explicit and disable the concrete instance lint.
-/
module

public import StackMHS.Betti.Singular.Dual
public import StackMHS.Betti.Singular.AnRegular
public import StackMHS.Geometry.PD.Defs
public import StackMHS.Betti.An.Plots
import StackMHS.Betti.An.Proper
import StackMHS.Geometry.PD.An

set_option linter.concreteInstances false

/-! # Analytification of a PD pair
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

open OAI.NumberTheory.Transcendence.Betti

variable [AnRegular] {S : Scheme.{0}} {D U X : SFT S} {i : D ⟶ X} {j : U ⟶ X}
    {d : ℕ}

lemma TruePair.supportPair (h : TruePair i j) (s : S.pt ℂ) :
    SupportPair (i.an s) (j.an s) where
  regular := X.bettiRegular s
  regular_bd := D.bettiRegular s
  embedding := (h.closed_an s).isEmbedding
  openEmbedding := h.open_an s
  cover := (h.range_an s).ge

lemma PDPair.compactPair (h : PDPair i j d) (s : S.pt ℂ) :
    CompactPair (i.an s) (j.an s) d where
  toSupportPair := h.toTruePair.supportPair s
  disjoint := by rw [h.toTruePair.range_an]; exact disjoint_compl_right
  compact := have := h.proper; X.π.compactSpace_an s
  dim := h.pureDim s

end AlgebraicGeometry.SFT
