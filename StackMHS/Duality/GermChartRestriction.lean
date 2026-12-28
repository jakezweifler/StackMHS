module

public import StackMHS.Duality.GermChartTrace

/-!
# Restriction of a finite action chart to a smaller orbit open

The group of the original chart acts on the smaller open. Restricting
after extension by zero agrees with extension by zero on this chart,
so the normalized integrals agree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids Function Set Topology
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice

namespace StackMHS.Betti.GermSum.Slice

open Sections

variable {K : Type} [Field K] {G : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : (Sp K).pt ℂ}
    {x : space G b} (A : SchemeChart G b x)
    {V W U : Set (space G b)} (hV : V ⊆ A.domain) (hst : Stable A V)

include hV hst in
theorem stable_inter (hs : Saturated (src G b) (tgt G b) U) :
    Stable A (V ∩ U) := by
  have h : Stable A (A.domain ∩ saturation G b U) := stable_preimage A (orbit G b '' U)
  rw [saturated_iff.mp hs] at h
  exact fun g y hy => ⟨hst g y hy.1,(h g y ⟨hV hy.1,hy.2⟩).2⟩

theorem saturation_inter (hs : Saturated (src G b) (tgt G b) U) (e : U ⊆ saturation G b V) :
    saturation G b (V ∩ U) = U := by
  have h := saturated_iff.mp hs
  refine Subset.antisymm ((preimage_mono (image_mono inter_subset_right)).trans h.subset) ?_
  intro z hz
  obtain ⟨y,hy,he⟩ := e hz
  exact ⟨y,⟨hy,h.subset ⟨z,hz,he.symm⟩⟩,he⟩

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]
    [CompactSpace (Orbit G b)] [Smooth (objects G).π]
    {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d)
    (o : IsOpen V) (L : AffineAround (objects G) b V) (hw : W ⊆ saturation G b V)

theorem chartTrace_extend (j : U ⊆ W) (p : IsOpen U) (hs : Saturated (src G b) (tgt G b) U)
    (z : Sections.top (src G b) (tgt G b) U (2*d)) :
    chartTrace hd A hV hst o L hw (send _ _ _ j z) =
      chartTrace hd A (inter_subset_left.trans hV) (stable_inter A hV hst hs) (o.inter p)
        (L.shrink inter_subset_left) (saturation_inter hs (j.trans hw)).symm.subset z := by
  rw [chartTrace_apply, chartTrace_apply]
  congr 1
  let e : V ∩ U ⊆ V := inter_subset_left
  let a := (saturation_inter hs (j.trans hw)).symm.subset
  have k := compactAt_extend_H A A (e.trans hV) hV (stable_inter A hV hst hs) hst
    (o.inter p) o a hw e j Subset.rfl z
  exact (congrArg (L.trace o hd) k.symm).trans
    ((L.shrink e).trace_push (o.inter p) hd L o hd (openInclusion e)
      (isOpenEmbedding_openInclusion e (o.inter p)) (holIsoAt_openInclusion e (o.inter p) o) _)

end StackMHS.Betti.GermSum.Slice
