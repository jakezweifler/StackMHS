module

public import StackMHS.Duality.GermSlice
public import StackMHS.Duality.OrbitOverlap
public import StackMHS.Duality.OpenPDCompactTrace

/-!
# Compactly supported classes on two charts of the same orbit open

The two pullbacks to the overlap coincide before taking cohomology.
Properness of the projections follows from the finite actions. The
cochain identity uses only the equality of source and target pullback
for the original invariant germs.
-/

@[expose] public noncomputable section

open Set Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Slice

variable {S : Scheme.{0}} {G : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : S.pt ℂ}
    {x x' : space G b} (A : SchemeChart G b x) (B : SchemeChart G b x')
    {V V' W : Set (space G b)} (hV : V ⊆ A.domain) (hV' : V' ⊆ B.domain)
    (hst : Stable A V) (hst' : Stable B V') (ho : IsOpen V) (ho' : IsOpen V')
    (hw : W ⊆ saturation G b V) (hw' : W ⊆ saturation G b V')
    [Etale (source G).hom] [UniversallyClosed (endpoints G).hom] [CompactSpace (Orbit G b)]
    (he : saturation G b V = saturation G b V')

theorem compactAt_overlap :
    (OpenPD.compactProperPull (ovSrc G b V V') (proper_ovSrc B hV' hst' ho ho' he)).comp
      (compactAt A hV hst ho hw) =
    (OpenPD.compactProperPull (ovTgt G b V V') (proper_ovTgt A hV hst ho ho' he)).comp
      (compactAt B hV' hst' ho' hw') := by
  refine Cx.Hom.ext fun i z => (compactSupport _).val_ext ?_
  let a := (Sections.forget _ _ _).f i z
  have hfix : (pull (src G b)).f i a = (pull (tgt G b)).f i a :=
    Sections.val_fixed _ _ ((Sections.supported _ _ _).val z)
  change (pull (ovSrc G b V V')).f i ((pull (incl V)).f i a) =
    (pull (ovTgt G b V V')).f i ((pull (incl V')).f i a)
  have es : (incl V).comp (ovSrc G b V V') = (src G b).comp (incl (overlap G b V V')) := rfl
  have et : (incl V').comp (ovTgt G b V V') = (tgt G b).comp (incl (overlap G b V V')) := rfl
  rw [← pull_comp_apply, ← pull_comp_apply, es, et, pull_comp_apply, pull_comp_apply, hfix]

theorem compactAt_overlap_H {i : ℤ} (z : (Sections.compacts (src G b) (tgt G b) W).H i) :
    (OpenPD.compactProperPull (ovSrc G b V V') (proper_ovSrc B hV' hst' ho ho' he)).H i
      ((compactAt A hV hst ho hw).H i z) =
    (OpenPD.compactProperPull (ovTgt G b V V') (proper_ovTgt A hV hst ho ho' he)).H i
      ((compactAt B hV' hst' ho' hw').H i z) := by
  have h := congrArg (fun f => f.H i) (compactAt_overlap A B hV hV' hst hst' ho ho' hw hw' he)
  rw [Cx.Hom.comp_H, Cx.Hom.comp_H] at h
  exact DFunLike.congr_fun h z

end StackMHS.Betti.GermSum.Slice
