module

public import StackMHS.Duality.GermSliceMaps
public import StackMHS.Duality.OrbitOverlap
public import StackMHS.Betti.An.Etale

/-!
# Analyticity of finite-action slices and their overlaps

Local inverse branches are continuous sections of the étale source, hence
are themselves local biholomorphisms. Composing with the target gives the
analytic action of isotropy even on stable opens away from the chosen center.
-/

@[expose] public noncomputable section

open Set Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence.Analytic

namespace StackMHS.Betti.GermSum.Slice

section

variable {X : Type} [TopologicalSpace X] [Plots X] {V W : Set X}

theorem holIsoAt_incl (hv : IsOpen V) (y : V) : HolIsoAt (incl V) y :=
  .subtype_val (hv.mem_nhds y.property)

theorem holIsoAt_openInclusion (e : V ⊆ W) (hv : IsOpen V) (hw : IsOpen W)
    (y : V) : HolIsoAt (openInclusion e) y :=
  ((holIsoAt_incl hw (openInclusion e y)).postcomp_iff
    (f := openInclusion e) (openInclusion e).continuous.continuousAt).mp (holIsoAt_incl hv y)

end

variable {S : Scheme.{0}} (G : GroupoidScheme S)
  [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : S.pt ℂ)
  [Etale (source G).hom]

theorem holIsoAt_src (r : relations G b) : HolIsoAt (src G b) r :=
  (source G).hom.holIsoAt_an (source G).over r

theorem holIsoAt_tgt (r : relations G b) : HolIsoAt (tgt G b) r :=
  have := target_etale_of_source G
  (target G).hom.holIsoAt_an (target G).over r

variable (V W : Set (space G b))

theorem holIsoAt_ovSrc (hv : IsOpen V) (hw : IsOpen W) (r : overlap G b V W) :
    HolIsoAt (ovSrc G b V W) r :=
  ((holIsoAt_incl hv _).postcomp_iff (f := ovSrc G b V W)
    (ovSrc G b V W).continuous.continuousAt).mp
      ((holIsoAt_src G b r.val).comp (f := incl (overlap G b V W))
        (holIsoAt_incl (isOpen_overlap G b V W hv hw) r))

theorem holIsoAt_ovTgt (hv : IsOpen V) (hw : IsOpen W) (r : overlap G b V W) :
    HolIsoAt (ovTgt G b V W) r :=
  ((holIsoAt_incl hw _).postcomp_iff (f := ovTgt G b V W)
    (ovTgt G b V W).continuous.continuousAt).mp
      ((holIsoAt_tgt G b r.val).comp (f := incl (overlap G b V W))
        (holIsoAt_incl (isOpen_overlap G b V W hv hw) r))

variable {G b V W} {x : space G b} (A : SchemeChart G b x)
    (hV : V ⊆ A.domain) (hst : Stable A V)

theorem holIsoAt_arrow (ho : IsOpen V) (g : Isotropy G b x) (y : V) :
    HolIsoAt (arrow A hV g) y := by
  apply ((holIsoAt_src G b _).postcomp_iff
    (f := arrow A hV g) (arrow A hV g).continuous.continuousAt).mp
  change HolIsoAt ((src G b).comp (arrow A hV g)) y
  rw [src_arrow]
  exact holIsoAt_incl ho y

theorem holIsoAt_action (ho : IsOpen V) (g : Isotropy G b x) (y : V) :
    HolIsoAt (homeoMap (action A hV hst g)) y := by
  apply ((holIsoAt_incl ho _).postcomp_iff (f := homeoMap (action A hV hst g))
    (action A hV hst g).continuous.continuousAt).mp
  change HolIsoAt ((incl V).comp (homeoMap (action A hV hst g))) y
  rw [← tgt_arrow]
  exact (holIsoAt_tgt G b _).comp (f := arrow A hV g) (holIsoAt_arrow A hV ho g y)

end StackMHS.Betti.GermSum.Slice
