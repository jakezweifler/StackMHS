/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Lefschetz/AnCart.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
Use the renamed continuity lemma.
-/
module

public import StackMHS.Betti.Lefschetz.TopCart
public import StackMHS.Betti.An.SFT
import StackMHS.Betti.An.Eval

/-! # Analytification of cartesian squares -/

public section

open CategoryTheory OAI.NumberTheory.Transcendence Topology

namespace AlgebraicGeometry

/-- A cartesian square gives a cartesian square of complex points. -/
lemma _root_.CategoryTheory.IsPullback.topCart_pt
    {X Y Z W : Scheme.{0}} {a : X ⟶ Y} {b : X ⟶ Z} {c : Y ⟶ W} {d : Z ⟶ W}
    (h : IsPullback a b c d) :
    TopCart (a.pt : X.pt ℂ → _) b.pt c.pt d.pt where
  comm x := by rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, h.w]
  isEmbedding := h.isEmbedding_pt
  lift y z e := ⟨h.ptLift y z e, h.ptLift_fst _ _ _, h.ptLift_snd _ _ _⟩
  continuous_j := c.continuous_pt
  continuous_q := d.continuous_pt

namespace SFT

/-- Relative version of `IsPullback.topCart_pt`. -/
lemma topCart_pt {S : Scheme.{0}} {X Y Z W : SFT S}
    {a : X ⟶ Y} {b : X ⟶ Z} {c : Y ⟶ W} {d : Z ⟶ W}
    (h : IsPullback a.hom b.hom c.hom d.hom) (s : S.pt ℂ) :
    TopCart (a.pt : X.pt s → _) b.pt c.pt d.pt where
  comm x := Subtype.ext (h.topCart_pt.comm x.val)
  isEmbedding := .of_comp ((a.continuous_pt s).prodMk (b.continuous_pt s))
      (continuous_subtypeVal.prodMap continuous_subtypeVal)
      (h.topCart_pt.isEmbedding.comp IsEmbedding.subtypeVal)
  lift y z e := by
    obtain ⟨x, hx, hx'⟩ := h.topCart_pt.lift y.val z.val (congrArg Subtype.val e)
    have : X.π.pt x = s := by rw [← a.pt_over, hx]; exact y.property
    exact ⟨⟨x, this⟩, Subtype.ext hx, Subtype.ext hx'⟩
  continuous_j := c.continuous_pt s
  continuous_q := d.continuous_pt s

end SFT

end AlgebraicGeometry
