module

public import StackMHS.Duality.OrbitOverlapProper
public import Mathlib.CategoryTheory.HomCongr

/-!
# Finite coverings on overlaps of local action charts

For two stable open subsets in local action charts, take the arrows
from the first subset to the second. Equal saturations mean that such
an arrow exists over every point of either subset. Composition with
one chosen arrow identifies a fiber with the set of arrows in a single
chart with prescribed source. The degree is therefore the size of the
isotropy group at the center of the opposite chart.
-/

@[expose] public noncomputable section

open Set Topology CategoryTheory AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice

namespace StackMHS.Betti.GermSum.Slice

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    (b : S.pt ℂ) (V W : Set (space G b))

/-- The transporter from V to W. -/
abbrev overlap := {r : relations G b | src G b r ∈ V ∧ tgt G b r ∈ W}

theorem isOpen_overlap (hv : IsOpen V) (hw : IsOpen W) : IsOpen (overlap G b V W) :=
  (hv.preimage (src G b).continuous).inter (hw.preimage (tgt G b).continuous)

def ovSrc : C(overlap G b V W, V) :=
  ⟨fun r => ⟨src G b r.val, r.property.1⟩,
    ((src G b).continuous.comp continuous_subtypeVal).subtype_mk _⟩

def ovTgt : C(overlap G b V W, W) :=
  ⟨fun r => ⟨tgt G b r.val, r.property.2⟩,
    ((tgt G b).continuous.comp continuous_subtypeVal).subtype_mk _⟩

theorem localHomeo_ovSrc [Etale (source G).hom] (hv : IsOpen V) (hw : IsOpen W) :
    IsLocalHomeomorph (ovSrc G b V W) := by
  apply IsLocalHomeomorph.of_comp _ hv.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (ovSrc G b V W).continuous
  exact (isLocalHomeomorph_source G b).comp
    (isOpen_overlap G b V W hv hw).isOpenEmbedding_subtypeVal.isLocalHomeomorph

theorem localHomeo_ovTgt [Etale (source G).hom] (hv : IsOpen V) (hw : IsOpen W) :
    IsLocalHomeomorph (ovTgt G b V W) := by
  apply IsLocalHomeomorph.of_comp _ hw.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    (ovTgt G b V W).continuous
  exact (isLocalHomeomorph_target G b).comp
    (isOpen_overlap G b V W hv hw).isOpenEmbedding_subtypeVal.isLocalHomeomorph

local notation "Ev" => evaluationPoint G b

private def asArrow {x y : space G b} (r : relations G b)
    (hs : src G b r = x) (ht : tgt G b r = y) : Ev x ⟶ Ev y :=
  ⟨ptOverEquiv b G.arrows r, congrArg (ptOverEquiv b G.objects) hs,
    congrArg (ptOverEquiv b G.objects) ht⟩

private def fromArrow {x y : space G b} (r : Ev x ⟶ Ev y) : relations G b :=
  (ptOverEquiv b G.arrows).symm r.arrow

private theorem fromArrow_src {x y : space G b} (r : Ev x ⟶ Ev y) :
    src G b (fromArrow G b r) = x :=
  (ptOverEquiv b G.objects).injective r.source_eq

private theorem fromArrow_tgt {x y : space G b} (r : Ev x ⟶ Ev y) :
    tgt G b (fromArrow G b r) = y :=
  (ptOverEquiv b G.objects).injective r.target_eq

omit [IsSFT G.arrows.hom] in
private theorem sigma_ext {x : space G b} {v w : W}
    {a : Ev x ⟶ Ev v.val} {c : Ev x ⟶ Ev w.val}
    (h : v = w) (he : a.arrow = c.arrow) :
    (⟨v, a⟩ : Σ y : W, Ev x ⟶ Ev y.val) = ⟨w, c⟩ := by
  subst w
  rw [show a = c from GroupoidScheme.EvaluationHom.ext he]

omit [IsSFT G.arrows.hom] in
private theorem sigma_ext' {x : space G b} {v w : V}
    {a : Ev v.val ⟶ Ev x} {c : Ev w.val ⟶ Ev x}
    (h : v = w) (he : a.arrow = c.arrow) :
    (⟨v, a⟩ : Σ y : V, Ev y.val ⟶ Ev x) = ⟨w, c⟩ := by
  subst w
  rw [show a = c from GroupoidScheme.EvaluationHom.ext he]

/-- The source fiber expressed in the actual evaluation groupoid. -/
private def fromSrc (x : V) :
    {r : overlap G b V W // ovSrc G b V W r = x} ≃ Σ y : W, Ev x.val ⟶ Ev y.val where
  toFun r := ⟨⟨_, r.val.property.2⟩, asArrow G b r.val.val (congrArg Subtype.val r.property) rfl⟩
  invFun r := ⟨⟨fromArrow G b r.2,
      (fromArrow_src G b r.2).symm ▸ x.property, (fromArrow_tgt G b r.2).symm ▸ r.1.property⟩,
    Subtype.ext (fromArrow_src G b r.2)⟩
  left_inv _ := rfl
  right_inv r := sigma_ext G b W (Subtype.ext (fromArrow_tgt G b r.2)) rfl

private def toTgt (y : W) :
    {r : overlap G b V W // ovTgt G b V W r = y} ≃ Σ x : V, Ev x.val ⟶ Ev y.val where
  toFun r := ⟨⟨_, r.val.property.1⟩,
    asArrow G b r.val.val rfl (congrArg Subtype.val r.property)⟩
  invFun r := ⟨⟨fromArrow G b r.2,
      (fromArrow_src G b r.2).symm ▸ r.1.property,
      (fromArrow_tgt G b r.2).symm ▸ y.property⟩,
    Subtype.ext (fromArrow_tgt G b r.2)⟩
  left_inv _ := rfl
  right_inv r := sigma_ext' G b V (Subtype.ext (fromArrow_src G b r.2)) rfl

private def invEquiv (x y : space G b) : (Ev x ⟶ Ev y) ≃ (Ev y ⟶ Ev x) where
  toFun r := inv r
  invFun r := inv r
  left_inv _ := IsIso.inv_inv
  right_inv _ := IsIso.inv_inv

/-- Inversion identifies target and source fibers. -/
private def fromTgt (y : W) :
    {r : overlap G b V W // ovTgt G b V W r = y} ≃ Σ x : V, Ev y.val ⟶ Ev x.val :=
  (toTgt G b V W y).trans (Equiv.sigmaCongrRight fun x => invEquiv G b x.val y.val)

variable {G b V W} {x : space G b} (A : SchemeChart G b x) (hV : V ⊆ A.domain)
    (hst : Stable A V)

private def chartFiber (v : V) :
    {r : overlap G b V V // ovSrc G b V V r = v} ≃ Isotropy G b x where
  toFun r := A.label ⟨r.val.val, hV r.val.property.1, hV r.val.property.2⟩
  invFun g := by
    have hs : src G b (arrow A hV g v) = v.val := A.source g (embed A hV v)
    have ht : tgt G b (arrow A hV g v) = (A.action g (embed A hV v)).val :=
      A.target g (embed A hV v)
    exact ⟨⟨arrow A hV g v, hs.symm ▸ v.property, ht.symm ▸ hst g (embed A hV v) v.property⟩,
      Subtype.ext hs⟩
  left_inv r := by
    let z : A.arrows := ⟨r.val.val, hV r.val.property.1, hV r.val.property.2⟩
    have h : A.src ((source G).continuous_pt b) z = embed A hV v :=
      Subtype.ext (congrArg (fun u : V => u.val) r.property)
    exact Subtype.ext (Subtype.ext (congrArg (fun z : A.arrows => z.val)
      ((congrArg (A.sheet (A.label z)) h.symm).trans (A.sheet_src _ z))))
  right_inv g := A.label_sheet g _

include hV hst in
private theorem chartArrowEquiv (z : space G b) (hz : z ∈ saturation G b V) :
    Nonempty ((Σ v : V, Ev z ⟶ Ev v.val) ≃ Isotropy G b x) := by
  obtain ⟨v, hv, h⟩ := hz
  obtain ⟨a, ha, ht⟩ := (orbit_eq_iff G b).mp h.symm
  let i : Ev z ≅ Ev v := asIso (asArrow G b a ha ht)
  let v' : V := ⟨v, hv⟩
  exact ⟨(Equiv.sigmaCongrRight (fun y : V => Iso.homCongr i (Iso.refl (Ev y.val)))).trans
    ((fromSrc G b V V v').symm.trans (chartFiber A hV hst v'))⟩

section Source

variable {y : space G b} (B : SchemeChart G b y) (hW : W ⊆ B.domain)
    (hst' : Stable B W) (hv : IsOpen V) (hw : IsOpen W)
    (hVW : saturation G b V = saturation G b W)

include hW hst' hVW

/-- Translation by an arrow out of v identifies the fiber with
the group of the chart on W. -/
theorem fiber_ovSrc (v : V) :
    Nonempty ({r : overlap G b V W // ovSrc G b V W r = v} ≃ Isotropy G b y) := by
  have h : v.val ∈ saturation G b W := by rw [← hVW]; exact ⟨_, v.property, rfl⟩
  obtain ⟨e⟩ := chartArrowEquiv B hW hst' v.val h
  exact ⟨(fromSrc G b V W v).trans e⟩

theorem degree_ovSrc (v : V) :
    Nat.card {r : overlap G b V W // ovSrc G b V W r = v} = Nat.card (Isotropy G b y) :=
  Nat.card_congr (fiber_ovSrc B hW hst' hVW v).some

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]
include hv hw

theorem proper_ovSrc : IsProperMap (ovSrc G b V W) :=
  proper_of_fiber_equiv _ (ovSrc G b V W).continuous
    (localHomeo_ovSrc G b V W hv hw).isOpenMap (fiber_ovSrc B hW hst' hVW)

theorem finite_ovSrc : FiniteCover (ovSrc G b V W) :=
  FiniteCover.of_proper (proper_ovSrc B hW hst' hv hw hVW) (localHomeo_ovSrc G b V W hv hw)

end Source

section Target

variable (hv : IsOpen V) (hw : IsOpen W)
    (hVW : saturation G b V = saturation G b W)

include hV hst hVW

/-- Translation and inversion identify the fiber at w with
the group of the chart on V. -/
theorem fiber_ovTgt (w : W) :
    Nonempty ({r : overlap G b V W // ovTgt G b V W r = w} ≃ Isotropy G b x) := by
  have h : w.val ∈ saturation G b V := by rw [hVW]; exact ⟨_, w.property, rfl⟩
  obtain ⟨e⟩ := chartArrowEquiv A hV hst w.val h
  exact ⟨(fromTgt G b V W w).trans e⟩

theorem degree_ovTgt (w : W) :
    Nat.card {r : overlap G b V W // ovTgt G b V W r = w} = Nat.card (Isotropy G b x) :=
  Nat.card_congr (fiber_ovTgt A hV hst hVW w).some

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]
include hv hw

theorem proper_ovTgt : IsProperMap (ovTgt G b V W) :=
  proper_of_fiber_equiv _ (ovTgt G b V W).continuous
    (localHomeo_ovTgt G b V W hv hw).isOpenMap (fiber_ovTgt A hV hst hVW)

theorem finite_ovTgt : FiniteCover (ovTgt G b V W) :=
  FiniteCover.of_proper (proper_ovTgt A hV hst hv hw hVW) (localHomeo_ovTgt G b V W hv hw)

end Target

end StackMHS.Betti.GermSum.Slice
