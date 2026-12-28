module

public import StackMHS.Duality.GermSliceChart

/-!
# Properness over the orbit open of a finite slice

Unlike the global orbit projection, the projection from a stable open
inside a single finite chart to its image is proper. This takes invariant
closed supports in the saturation to compact supports on the chart when
the orbit space is compact.
-/

@[expose] public noncomputable section

open Set Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice

namespace StackMHS.Betti.GermSum.Slice

variable {S : Scheme.{0}} {G : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : S.pt ℂ}
    {x : space G b} (A : SchemeChart G b x)
    {V : Set (space G b)} (hV : V ⊆ A.domain) (hst : Stable A V)

def orbitMap (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    (b : S.pt ℂ) (V : Set (space G b)) : V → (orbit G b '' V) :=
  fun y => ⟨orbit G b y.val,mem_image_of_mem _ y.property⟩

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]

include hV hst in
theorem proper_orbitMap (ho : IsOpen V) : IsProperMap (orbitMap G b V) := by
  have hopen : IsOpenQuotientMap (orbitMap G b V) := by
    constructor
    · rintro ⟨_,y,hy,rfl⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    · exact ((isQuotientMap_orbit G b).continuous.comp continuous_subtypeVal).subtype_mk _
    · exact ((isOpenQuotientMap_orbit G b).isOpenMap.comp ho.isOpenMap_subtypeVal).codRestrict _
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr ⟨hopen.continuous,?_,?_⟩
  · intro K hk
    apply hopen.isQuotientMap.isClosed_preimage.mp
    have he : orbitMap G b V ⁻¹' (orbitMap G b V '' K) =
        ⋃ g, (action A hV hst g) ⁻¹' K := by
      ext y
      constructor
      · rintro ⟨z,hz,he⟩
        obtain ⟨g,rfl⟩ := (orbit_eq_action A hV hst y z).mp (congrArg Subtype.val he.symm)
        exact mem_iUnion.mpr ⟨g,hz⟩
      · intro hy
        obtain ⟨g,hg⟩ := mem_iUnion.mp hy
        exact ⟨_,hg,Subtype.ext ((orbit_eq_action A hV hst y _).mpr ⟨g,rfl⟩).symm⟩
    rw [he]
    exact isClosed_iUnion_of_finite fun g => hk.preimage (action A hV hst g).continuous
  · intro z
    obtain ⟨y,rfl⟩ := hopen.surjective z
    refine Set.Finite.isCompact ((finite_range (fun g => action A hV hst g y)).subset ?_)
    intro a ha
    exact (orbit_eq_action A hV hst y a).mp (congrArg Subtype.val (Eq.symm ha))

include hV hst in
theorem compact_over [CompactSpace (Orbit G b)] (ho : IsOpen V) {K : Set (space G b)}
    (hk : IsClosed K) (hs : K ⊆ saturation G b V)
    (hi : ∀ u v, orbit G b u = orbit G b v → u ∈ K → v ∈ K) :
    IsCompact ((incl V) ⁻¹' K) := by
  have he : orbit G b ⁻¹' (orbit G b '' K) = K := by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro v ⟨u,hu,e⟩
    exact hi u v e hu
  have hcl : IsClosed (orbit G b '' K) :=
    (isQuotientMap_orbit G b).isClosed_preimage.mp (by rwa [he])
  have hsub : orbit G b '' K ⊆ range (Subtype.val : (orbit G b '' V) → Orbit G b) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨⟨_,hs hu⟩,rfl⟩
  have hcompact : IsCompact ((Subtype.val : (orbit G b '' V) → Orbit G b) ⁻¹' (orbit G b '' K)) :=
    Subtype.isCompact_iff.mpr (by rw [image_preimage_eq_of_subset hsub]; exact hcl.isCompact)
  have hm := (proper_orbitMap A hV hst ho).isCompact_preimage hcompact
  change IsCompact ((incl V) ⁻¹' (orbit G b ⁻¹' (orbit G b '' K))) at hm
  rwa [he] at hm

end StackMHS.Betti.GermSum.Slice
