module

import StackMHS.Duality.GermIntegral

open Set AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.GermSum StackMHS.Betti.GermSum.Slice

noncomputable section

local notation "b" => Sp.pt (RingHom.id ℂ)

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [Etale (source G).hom] [IsProper (endpoints G).hom] [Smooth (objects G).π]
    [CompactSpace (Orbit G b)] {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d)

-- U need not be compact or have finitely many components.
example (U : Set (space G b)) (o : IsOpen U) (s : Sections.Saturated (src G b) (tgt G b) U)
    (m : ℤ) :
    (Sections.ordinary (src G b) (tgt G b) U).H (2*d-m) ≃ₗ[ℚ]
      Module.Dual ℚ ((Sections.compacts (src G b) (tgt G b) U).H m) :=
  LinearEquiv.ofBijective _ (integral_bijective hd o s (sub_add_cancel (2*(d : ℤ)) m))

#check @integral_bijective
#check @integral_chart
#print axioms Sections.cup_natural
#print axioms project_fixed
#print axioms project_id
#print axioms support_project
#print axioms project_naturality
#print axioms Sections.splits_of_cutoff
#print axioms Sections.compact_shortExact
#print axioms Sections.ordinary_shortExact
#print axioms Sections.adjoint_finite
#print axioms Sections.trace_finite
#print axioms Sections.exists_trace_of_local
#print axioms toLevelOrdinary_bijective
#print axioms toLevelSupported_bijective
#print axioms toLevel_cup
#print axioms split_objects_both
#print axioms exists_affineAround
#print axioms AffineAround.trace_bijective
#print axioms AffineAround.trace_eq
#print axioms AffineAround.trace_pull
#print axioms AffineAround.trace_push
#print axioms generated_inChart
#print axioms fixed_bijective
#print axioms fixed_compact_bijective
#print axioms chartTrace_bijective
#print axioms chartTrace_extend
#print axioms chartIntegral_extend
#print axioms exists_integral
#print axioms integral_unique
#print axioms integral_chart
#print axioms integral_bijective
