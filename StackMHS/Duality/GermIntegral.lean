module

public import StackMHS.Duality.GermChartRestriction
public import StackMHS.Duality.GermChartOverlap
public import StackMHS.Duality.GermObjects
public import StackMHS.Geometry.ProperOrbitLocal

/-!
# Integration and rational duality on the orbit space

The trace on an orbit open is characterized by integration on finite
action charts with the stabilizer denominator. Its compatibility on
nested opens comes from two facts. Intersecting a fixed chart with a
saturated open commutes with extension by zero. On two charts over
the same open the normalized traces agree by passage to the overlap.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids Function Set Topology
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice

namespace StackMHS.Betti.GermSum.Slice

open Sections

variable {K : Type} [Field K] {G : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : (Sp K).pt ℂ}
    [Etale (source G).hom] [IsProper (endpoints G).hom] [Smooth (objects G).π]
    [CompactSpace (Orbit G b)] {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d)
    {U W : Set (space G b)}

theorem exists_chartIntegral (h : InChart G b W) :
    ∃ τ : Module.Dual ℚ (Sections.top (src G b) (tgt G b) W (2*d)),
      ∀ (x : space G b) (A : SchemeChart G b x) (V : Set (space G b))
        (hV : V ⊆ A.domain) (hst : Stable A V) (o : IsOpen V)
        (L : AffineAround (objects G) b V) (e : saturation G b V = W),
        τ = chartTrace hd A hV hst o L e.symm.subset := by
  obtain ⟨x,A,V,hV,hst,o,e,⟨L⟩⟩ := h.representative
  refine ⟨chartTrace hd A hV hst o L e.symm.subset, ?_⟩
  intro y B T hT hst' p M f
  ext z
  exact chartTrace_overlap A B hV hT hst hst' o p e.symm.subset f.symm.subset
    (e.trans f.symm) L M hd z

def chartIntegral (W : Set (space G b)) (h : InChart G b W) :
    Module.Dual ℚ (Sections.top (src G b) (tgt G b) W (2*d)) :=
  (exists_chartIntegral hd h).choose

theorem chartIntegral_bijective (W : Set (space G b)) (h : InChart G b W)
    (i j : ℤ) (e : i+j=2*(d : ℤ)) : Bijective (form (chartIntegral hd W h) e) := by
  obtain ⟨x,A,V,hV,hst,o,f,⟨L⟩⟩ := h.representative
  rw [chartIntegral, (exists_chartIntegral hd h).choose_spec x A V hV hst o L f]
  exact chartTrace_bijective hd A hV hst o L _ f.symm i j e

theorem chartIntegral_extend (U W : Set (space G b)) (hu : InChart G b U) (hw : InChart G b W)
    (j : U ⊆ W) (z : Sections.top (src G b) (tgt G b) U (2*d)) :
    chartIntegral hd W hw (send _ _ _ j z) = chartIntegral hd U hu z := by
  obtain ⟨x,A,V,hV,hst,o,f,⟨L⟩⟩ := hw.representative
  have s := hu.2.1
  have e := saturation_inter s (j.trans f.symm.subset)
  rw [chartIntegral, chartIntegral, (exists_chartIntegral hd hw).choose_spec x A V hV hst o L f,
    (exists_chartIntegral hd hu).choose_spec x A (V ∩ U) (inter_subset_left.trans hV)
      (stable_inter A hV hst s) (o.inter hu.1) (L.shrink inter_subset_left) e]
  exact chartTrace_extend A hV hst hd o L f.symm.subset j hu.1 s z

theorem exists_integral (o : IsOpen U) (s : Saturated (src G b) (tgt G b) U) :
    ∃ τ : Module.Dual ℚ (Sections.top (src G b) (tgt G b) U (2*d)),
      (∀ W, ∀ h : InChart G b W, ∀ j : W ⊆ U, ∀ z,
        τ (send _ _ _ j z) = chartIntegral hd W h z) ∧
      ∀ (i m : ℤ) (e : i+m=2*(d : ℤ)), Bijective (form τ e) := by
  have := locallyCompactSpace_pt (objects G) b
  obtain ⟨c,hn⟩ := nerve_normalized G b
  exact exists_trace_of_local (fun a p r t => split_objects_both hn a p r t)
    (fun _ h => h.1) (fun _ h => h.2.1) inChart_down (chartIntegral hd)
    (chartIntegral_extend hd) (chartIntegral_bijective hd) (generated_inChart o s)

def integral (o : IsOpen U) (s : Saturated (src G b) (tgt G b) U) :
    Module.Dual ℚ (Sections.top (src G b) (tgt G b) U (2*d)) :=
  (exists_integral hd o s).choose

theorem integral_bijective (o : IsOpen U) (s : Saturated (src G b) (tgt G b) U)
    {i m : ℤ} (e : i+m=2*(d : ℤ)) : Bijective (form (integral hd o s) e) :=
  (exists_integral hd o s).choose_spec.2 _ _ e

theorem integral_chart (o : IsOpen U) (s : Saturated (src G b) (tgt G b) U)
    (h : InChart G b W) (j : W ⊆ U)
    {x : space G b} (A : SchemeChart G b x) {V : Set (space G b)}
    (hV : V ⊆ A.domain) (hst : Stable A V) (p : IsOpen V)
    (L : AffineAround (objects G) b V) (e : saturation G b V = W)
    (z : Sections.top (src G b) (tgt G b) W (2*d)) :
    integral hd o s (send _ _ _ j z) = (Nat.card (Isotropy G b x) : ℚ)⁻¹ *
      L.trace p hd ((compactAt A hV hst p e.symm.subset).H _ z) := by
  rw [integral, (exists_integral hd o s).choose_spec.1 W h j z, chartIntegral,
    (exists_chartIntegral hd h).choose_spec x A V hV hst p L e, chartTrace_apply]

theorem integral_unique (o : IsOpen U) (s : Saturated (src G b) (tgt G b) U)
    (τ : Module.Dual ℚ (Sections.top (src G b) (tgt G b) U (2*d)))
    (h : ∀ V, ∀ hv : InChart G b V, ∀ v : V ⊆ U, ∀ z,
      τ (send _ _ _ v z) = chartIntegral hd V hv z) : τ = integral hd o s := by
  have := locallyCompactSpace_pt (objects G) b
  obtain ⟨c,hn⟩ := nerve_normalized G b
  have ht := trace_finite (fun a p r t => (split_objects_both hn a p r t).1)
    (fun _ h => h.1) (fun _ h => h.2.1) inChart_down
    (fun V hv => top_high _ (chartIntegral_bijective hd V hv))
    (chartIntegral hd) (chartIntegral_extend hd) (generated_inChart o s)
  exact ht.unique h (exists_integral hd o s).choose_spec.1

end StackMHS.Betti.GermSum.Slice
