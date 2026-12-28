module

public import StackMHS.Duality.GermSliceSupported

/-!
# Cup-compatible comparison on finite-action slices

Both identifications are induced by the same restriction of cochains.
The inverse maps are independent of choices of representatives, averaging
or extensions used in proving surjectivity.
-/

@[expose] public noncomputable section

open Set Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Slice

variable {S : Scheme.{0}} {G : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : S.pt ℂ}
    {x : space G b} (A : SchemeChart G b x)
    {V : Set (space G b)} (hV : V ⊆ A.domain) (hst : Stable A V) (ho : IsOpen V)
    [Etale (source G).hom] [UniversallyClosed (endpoints G).hom] {i j k : ℤ}

theorem ordinaryEquiv_apply
    (z : (Sections.ordinary (src G b) (tgt G b) (saturation G b V)).H i) :
    (ordinaryEquiv A hV hst ho i z).val = (ordinaryMap G b V).H i z := rfl

variable [CompactSpace (Orbit G b)]

theorem compactEquiv_apply
    (z : (Sections.compacts (src G b) (tgt G b) (saturation G b V)).H i) :
    (compactEquiv A hV hst ho i z).val = (compactMap A hV hst ho).H i z := rfl

theorem maps_cup :
    (Sections.cup (src G b) (tgt G b) (saturation G b V)).Maps (compactCup V)
      (ordinaryMap G b V) (compactMap A hV hst ho) (compactMap A hV hst ho) := by
  intro i j k h u v
  obtain ⟨w,rfl⟩ := Sections.read_surjective _ _ _ i u
  apply (compactSupport V).val_ext
  exact pull_product (incl V) h ((Sections.val _ _).f i w) ((Sections.forget _ _ _).f j v)

/-- Restriction intertwines the actual cup products in cohomology. -/
theorem compactEquiv_cup (h : i+j=k)
    (u : (Sections.ordinary (src G b) (tgt G b) (saturation G b V)).H i)
    (v : (Sections.compacts (src G b) (tgt G b) (saturation G b V)).H j) :
    (compactEquiv A hV hst ho k ((Sections.cup _ _ _).H h u v)).val =
      (compactCup V).H h (ordinaryEquiv A hV hst ho i u).val (compactEquiv A hV hst ho j v).val :=
  Cx.Pairing.Maps.H h (maps_cup A hV hst ho) u v

variable {W : Set (space G b)} (hw : W ⊆ saturation G b V)

/-- Restriction after extending a supported section from a smaller orbit open. -/
def compactAt :
    Sections.compacts (src G b) (tgt G b) W ⟶ₖ compact V :=
  (compactMap A hV hst ho).comp (Sections.extend _ _ hw)

theorem val_compactAt (z : (Sections.compacts (src G b) (tgt G b) W).E i) :
    (val V).f i ((compactAt A hV hst ho hw).f i z) =
      (pull (incl V)).f i ((Sections.forget _ _ _).f i z) := rfl

theorem compactAt_H (z : (Sections.compacts (src G b) (tgt G b) W).H i) :
    (compactAt A hV hst ho hw).H i z =
      (compactEquiv A hV hst ho i ((Sections.extend _ _ hw).H i z)).val := by
  rw [compactAt, Cx.Hom.comp_H]
  rfl

end StackMHS.Betti.GermSum.Slice
