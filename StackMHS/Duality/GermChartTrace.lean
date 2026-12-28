module

public import StackMHS.Duality.GermAffine
public import StackMHS.Duality.GermFixedDual
public import StackMHS.Duality.GermCover
public import StackMHS.Duality.GermSliceAnalytic

/-!
# The trace on a single orbit open

Integrate on the finite action chart and divide by the order of its
group, including the ineffective stabilizer. An open inside the chart
can omit the center. Its restricted action still uses the same group.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids Function Set Topology
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice

namespace StackMHS.Betti.GermSum.Slice

open Sections

variable {K : Type} [Field K] {G : GroupoidScheme (Sp K)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    {b : (Sp K).pt ℂ} [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]
    [CompactSpace (Orbit G b)] [Smooth (objects G).π]
    {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d)
    {x : space G b} (A : SchemeChart G b x)
    {V W : Set (space G b)} (hV : V ⊆ A.domain) (hst : Stable A V)
    (o : IsOpen V) (L : AffineAround (objects G) b V) (hw : W ⊆ saturation G b V)

def chartTrace : Module.Dual ℚ (Sections.top (src G b) (tgt G b) W (2*d)) :=
  (Nat.card (Isotropy G b x) : ℚ)⁻¹ •
    (L.trace o hd).comp ((compactAt A hV hst o hw).H (2*d)).toRatLinearMap

theorem chartTrace_apply (z : Sections.top (src G b) (tgt G b) W (2*d)) :
    chartTrace hd A hV hst o L hw z = (Nat.card (Isotropy G b x) : ℚ)⁻¹ *
      L.trace o hd ((compactAt A hV hst o hw).H (2*d) z) := rfl

theorem chartTrace_bijective (eq : W = saturation G b V) (i j : ℤ) (e : i+j=2*(d : ℤ)) :
    Bijective (form (chartTrace hd A hV hst o L hw) e) := by
  subst W
  have hp := fixed_compact_bijective (action A hV hst) (L.trace o hd)
    (fun g y => L.trace_homeo o hd (action A hV hst g) (holIsoAt_action A hV hst o g) y)
    e (L.trace_bijective o hd e)
  refine bijective_transport (ordinaryEquiv A hV hst o i) (compactEquiv A hV hst o j)
    _ _ (Nat.card (Isotropy G b x) : ℚ)⁻¹ (inv_ne_zero (by exact_mod_cast Nat.card_pos.ne')) ?_ hp
  intro u v
  change chartTrace hd A hV hst o L hw ((Sections.cup _ _ _).H e u v) = _
  rw [chartTrace_apply, compactAt_H]
  have h (z : Sections.top (src G b) (tgt G b) (saturation G b V) (2*d)) :
      (Sections.extend _ _ hw).H (2*d) z = z := send_refl hw z
  rw [h, compactEquiv_cup]
  rfl

end StackMHS.Betti.GermSum.Slice
