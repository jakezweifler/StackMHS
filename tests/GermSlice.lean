import StackMHS.Duality.GermSliceMaps
import StackMHS.Duality.GermSliceOverlap

open Set Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice

#print axioms compactSupport
#print axioms compactPull
#print axioms compactCup
#print axioms compactPull_cup
#print axioms compactPush_id
#print axioms compactPush_comp
#print axioms fixedHEquiv
#print axioms action
#print axioms orbit_eq_action
#print axioms proper_orbitMap
#print axioms compact_over
#print axioms familySetoid
#print axioms single_label
#print axioms extend_strict
#print axioms strict_representative
#print axioms extend_fixed
#print axioms ordinaryMap_injective
#print axioms ordinaryMap_range
#print axioms ordinaryEquiv
#print axioms cut_section
#print axioms support_saturation
#print axioms extend_compact
#print axioms compactMap_injective
#print axioms compactMap_range
#print axioms compactEquiv
#print axioms maps_cup
#print axioms compactEquiv_cup
#print axioms compactAt_H
#print axioms compactAt_extend_H
#print axioms compactAt_overlap_H

#check @ordinaryEquiv
#check @compactEquiv
#check @compactEquiv_cup
#check @compactAt_extend_H
#check @compactAt_overlap_H

noncomputable section

variable {S : Scheme.{0}} {G : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : S.pt ℂ}
    [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]
    {x : space G b} (A : SchemeChart G b x) (i : ℤ)

example :
    (Sections.ordinary (src G b) (tgt G b) (saturation G b A.domain)).H i ≃ₗ[ℚ]
      fixedOrdinary (action A subset_rfl (fun g y _ => (A.action g y).property)) i :=
  ordinaryEquiv A subset_rfl (fun g y _ => (A.action g y).property) A.isOpen i

variable [CompactSpace (Orbit G b)] (O : Set (Orbit G b)) (ho : IsOpen O)

example :
    (Sections.compacts (src G b) (tgt G b)
      (saturation G b (A.domain ∩ orbit G b ⁻¹' O))).H i ≃ₗ[ℚ]
        fixedCompact (action A inter_subset_left (stable_preimage A O)) i :=
  compactEquiv A inter_subset_left (stable_preimage A O)
    (A.isOpen.inter (ho.preimage (isQuotientMap_orbit G b).continuous)) i

end
