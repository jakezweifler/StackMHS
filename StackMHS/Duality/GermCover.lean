module

public import StackMHS.Duality.GermSliceChart
public import StackMHS.Duality.GermGlue
public import StackMHS.Duality.GermAffine

/-!
# A finite cover by saturated opens inside local action charts

First cover the compact ambient orbit space. Intersecting with any
saturated open gives a finite cover of that open in which each piece
comes from an open subset stable under a finite group.
-/

@[expose] public noncomputable section

open AlgebraicGeometry Stacks.Groupoids Set Topology
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open StackMHS.Betti.OpenPD.Gluing

namespace StackMHS.Betti.GermSum.Slice

open Sections

variable {K : Type} [Field K] (G : GroupoidScheme (Sp K))
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (b : (Sp K).pt ℂ)

/-- A saturated open covered by a single finite action chart. -/
def InChart (V : Set (space G b)) : Prop :=
  IsOpen V ∧ Saturated (src G b) (tgt G b) V ∧
    ∃ x, ∃ A : SchemeChart G b x, V ⊆ saturation G b A.domain ∧
      Nonempty (AffineAround (objects G) b A.domain)

variable {G b} {V W : Set (space G b)}

theorem sat_saturation (V : Set (space G b)) :
    Saturated (src G b) (tgt G b) (saturation G b V) := by
  intro r
  change orbit G b ((target G).pt r) ∈ orbit G b '' V ↔ orbit G b ((source G).pt r) ∈ orbit G b '' V
  rw [orbit_source]

theorem saturated_iff {V : Set (space G b)} :
    Saturated (src G b) (tgt G b) V ↔ saturation G b V = V := by
  constructor
  · intro h
    apply Subset.antisymm _ (subset_preimage_image _ _)
    rintro y ⟨x,hx,e⟩
    obtain ⟨r,rfl,rfl⟩ := (orbit_eq_iff G b).mp e
    exact (h r).mpr hx
  · intro e
    rw [← e]
    exact sat_saturation _

theorem inChart_down (h : InChart G b V) (w : W ⊆ V) (o : IsOpen W)
    (s : Saturated (src G b) (tgt G b) W) : InChart G b W := by
  obtain ⟨_,_,x,A,a,aff⟩ := h
  exact ⟨o,s,x,A,w.trans a,aff⟩

theorem InChart.representative (h : InChart G b V) :
    ∃ (x : space G b) (A : SchemeChart G b x) (W : Set (space G b)),
      W ⊆ A.domain ∧ Stable A W ∧ IsOpen W ∧ saturation G b W = V ∧
      Nonempty (AffineAround (objects G) b W) := by
  obtain ⟨o,s,x,A,a,aff⟩ := h
  have e := saturated_iff.mp s
  refine ⟨x,A,A.domain ∩ V,inter_subset_left,?_,A.isOpen.inter o,?_,⟨aff.some.shrink inter_subset_left⟩⟩
  · have h : Stable A (A.domain ∩ saturation G b V) := stable_preimage A (orbit G b '' V)
    rwa [e] at h
  · refine Subset.antisymm ((preimage_mono (image_mono inter_subset_right)).trans e.subset) ?_
    intro y hy
    obtain ⟨z,hz,he⟩ := a hy
    have hz' : z ∈ V := e.subset ⟨y,hy,he.symm⟩
    exact ⟨z,⟨hz,hz'⟩,he⟩

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]

theorem generated_inChart [CompactSpace (Orbit G b)] (o : IsOpen V)
    (s : Saturated (src G b) (tgt G b) V) : Generated (InChart G b) V := by
  classical
  choose O op hx aff using exists_affineAround (objects G) b
  choose A hA using fun x : space G b => exists_schemeChart G b x ((op x).mem_nhds (hx x))
  let D (x : space G b) := orbit G b '' (A x).domain
  have q := isOpenQuotientMap_orbit G b
  have d (x : space G b) : IsOpen (D x) := q.isOpenMap _ (A x).isOpen
  have cover : univ ⊆ ⋃ x, D x := by
    intro y _
    obtain ⟨x,rfl⟩ := q.surjective y
    exact mem_iUnion.mpr ⟨x,x,(A x).mem,rfl⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover D d cover
  let L (x : space G b) := V ∩ saturation G b (A x).domain
  have hL (x) : InChart G b (L x) :=
    ⟨o.inter ((d x).preimage q.continuous), s.inter (sat_saturation _), x,A x,inter_subset_right,
      ⟨(aff x).some.shrink (hA x)⟩⟩
  have eq : (⋃ x ∈ I, L x) = V := by
    apply Subset.antisymm (iUnion₂_subset fun _ _ => inter_subset_left)
    intro y hy
    obtain ⟨x,hx,e⟩ := mem_iUnion₂.mp (hI (mem_univ (orbit G b y)))
    exact mem_iUnion₂.mpr ⟨x,hx,hy,e⟩
  rw [← eq]
  clear eq hI
  induction I using Finset.induction_on with
  | empty => simpa using (Generated.empty (B := InChart G b))
  | insert x I _ ih =>
    rw [Finset.set_biUnion_insert]
    exact .insert (hL x) ih

end StackMHS.Betti.GermSum.Slice
