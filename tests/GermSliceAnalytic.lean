module

import StackMHS.Duality.GermSliceAnalytic
import StackMHS.Duality.OpenPDCovering

open CategoryTheory AlgebraicGeometry Stacks.Groupoids Topology
open StackMHS.Betti StackMHS.Betti.OrbitSlice StackMHS.Descent.Groupoid
open StackMHS.Betti.GermSum.Slice
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.Betti
open scoped StackMHS.Betti.OrbitSlice

noncomputable section

#check @holIsoAt_action
#check @holIsoAt_ovSrc
#check @holIsoAt_ovTgt
#check @holIsoAt_openInclusion

#print axioms holIsoAt_incl
#print axioms holIsoAt_openInclusion
#print axioms holIsoAt_src
#print axioms holIsoAt_tgt
#print axioms holIsoAt_ovSrc
#print axioms holIsoAt_ovTgt
#print axioms holIsoAt_arrow
#print axioms holIsoAt_action

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
  [Etale (source G).hom]
local notation "b" => Sp.pt (RingHom.id ℂ)

variable {x : space G b} (A : SchemeChart G b x)
  {V : Set (space G b)} (hV : V ⊆ A.domain) (hst : Stable A V) (ho : IsOpen V)

/-- The trace on a stable analytic open is invariant under the local action. -/
example {X D U : Type} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace U]
    [Plots U] {a : C(D,X)} {j : C(U,X)} {d : ℕ} (p : CompactPair a j d)
    (f : C(V,U)) (hf : IsOpenEmbedding f) (af : ∀ y, HolIsoAt f y)
    (g : Isotropy G b x) (z : (compact V).H (2*d)) :
    OpenPD.compactTrace p f hf ((compactPull (action A hV hst g)).H _ z) =
      OpenPD.compactTrace p f hf z :=
  OpenPD.compactTrace_homeo p f hf p f hf af af _
    (holIsoAt_action A hV hst ho g) z
