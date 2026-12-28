module

public import StackMHS.Duality.GermAffine
public import StackMHS.Duality.GermSliceOverlap
public import StackMHS.Duality.GermSliceAnalytic
public import StackMHS.Duality.OrbitOverlapAffine

/-!
# Compatibility of normalized local traces

The two pullbacks of a compactly supported invariant class agree on
the transporter of the charts. The source covering has degree the
order of the group in the target chart, and conversely. Applying the
trace on one affine neighborhood of this transporter thus gives the
equality after dividing each chart trace by its own group order.
-/

@[expose] public noncomputable section

open Set Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice

namespace StackMHS.Betti.GermSum.Slice

private theorem normalize {a b : ℚ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : (n : ℚ) * a = (m : ℚ) * b) :
    (m : ℚ)⁻¹ * a = (n : ℚ)⁻¹ * b := by
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (Nat.cast_ne_zero.mpr hm)
    (Nat.cast_ne_zero.mpr hn), mul_comm a, mul_comm b]
  exact h

variable {K : Type} [Field K] {G : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : (Sp K).pt ℂ}
    {x x' : space G b} (A : SchemeChart G b x) (B : SchemeChart G b x')
    {V V' W : Set (space G b)} (hV : V ⊆ A.domain) (hV' : V' ⊆ B.domain)
    (hst : Stable A V) (hst' : Stable B V') (ho : IsOpen V) (ho' : IsOpen V')
    (hw : W ⊆ saturation G b V) (hw' : W ⊆ saturation G b V')
    [Etale (source G).hom] [IsProper (endpoints G).hom] [Smooth (objects G).π]
    [CompactSpace (Orbit G b)] (he : saturation G b V = saturation G b V')
    (L : AffineAround (objects G) b V) (L' : AffineAround (objects G) b V')
    {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d)

include he in
/-- The compact trace divided by the order of the local chart group
depends only on the saturated open. -/
theorem chartTrace_overlap (z : (Sections.compacts (src G b) (tgt G b) W).H (2*d)) :
    (Nat.card (Isotropy G b x) : ℚ)⁻¹ *
      L.trace ho hd ((compactAt A hV hst ho hw).H (2*d) z) =
    (Nat.card (Isotropy G b x') : ℚ)⁻¹ *
      L'.trace ho' hd ((compactAt B hV' hst' ho' hw').H (2*d) z) := by
  have := L.affine
  have := L.immersion
  have := L'.affine
  have := L'.immersion
  obtain ⟨T, r, hT, hr, hcov⟩ := exists_affine_overlap G b L.f L'.f L.cover L'.cover
  let R : AffineAround (arrows G) b (overlap G b V V') := ⟨T, r, hT, hr, hcov⟩
  have hor := isOpen_overlap G b V V' ho ho'
  have := (source G).smooth_π
  have hdr : ∀ y, (arrows G).π.rdim y = d := fun y => ((source G).rdim_π y).trans (hd _)
  have hs := R.trace_pull hor hdr L ho hd (ovSrc G b V V')
    (proper_ovSrc B hV' hst' ho ho' he) (holIsoAt_ovSrc G b V V' ho ho')
    (degree_ovSrc B hV' hst' he) ((compactAt A hV hst ho hw).H (2*d) z)
  have ht := R.trace_pull hor hdr L' ho' hd (ovTgt G b V V')
    (proper_ovTgt A hV hst ho ho' he) (holIsoAt_ovTgt G b V V' ho ho')
    (degree_ovTgt A hV hst he) ((compactAt B hV' hst' ho' hw').H (2*d) z)
  have e := compactAt_overlap_H A B hV hV' hst hst' ho ho' hw hw' he z
  exact normalize Nat.card_pos.ne' Nat.card_pos.ne'
    (hs.symm.trans ((congrArg (R.trace hor hdr) e).trans ht))

end StackMHS.Betti.GermSum.Slice
