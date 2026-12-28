module

public import StackMHS.Duality.GermSlice
public import StackMHS.Duality.OpenPDCompact
public import StackMHS.Betti.Finiteness

/-!
# Extension by zero and restriction to nested finite charts

On a larger slice the supported class has the same restriction on
the smaller slice and zero germs on its complement. Thus restriction
of classes commutes with compact pushforward under the open inclusion.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Slice

variable {i : ℤ}

section Open

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A compact cochain with support in an embedded open is determined by
its restriction. -/
theorem compactPush_eq [T2Space X] [MetrizableSpace Y]
    (f : C(X,Y)) (hf : IsOpenEmbedding f) (x : (compact X).E i) (y : (compact Y).E i)
    (he : (pull f).f i ((val Y).f i y) = (val X).f i x)
    (hs : support ((val Y).f i y) ⊆ range f) :
    (compactPush f hf.isLocalHomeomorph).f i x = y := by
  apply (compactSupport Y).val_ext
  let a := (val Y).f i ((compactPush f hf.isLocalHomeomorph).f i x)
  let c := (val Y).f i y
  have ha : support a ⊆ range f :=
    (support_push f hf.isLocalHomeomorph _ (properSupport_of_compact _ (compact_val x))).trans
      (image_subset_range _ _)
  have hp : (pull f).f i a = (pull f).f i c :=
    (OpenPD.pull_compactPush f hf x).trans he.symm
  change a = c
  apply GermSum.ext
  intro p
  by_cases hm : p ∈ range f
  · obtain ⟨z,rfl⟩ := hm
    rw [← branch_pull f hf.isLocalHomeomorph z rfl a, hp, branch_pull]
  · exact ((notMem_support _ _).mp (fun h => hm (ha h))).trans
      ((notMem_support _ _).mp (fun h => hm (hs h))).symm

abbrev openInclusion {V V' : Set X} (e : V ⊆ V') : C(V,V') :=
  ⟨inclusion e,continuous_inclusion e⟩

theorem isOpenEmbedding_openInclusion {V V' : Set X} (e : V ⊆ V') (ho : IsOpen V) :
    IsOpenEmbedding (openInclusion e) :=
  IsOpenEmbedding.inclusion e (ho.preimage continuous_subtypeVal)

end Open

variable {S : Scheme.{0}} {G : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : S.pt ℂ}
    {x x' : space G b} (A : SchemeChart G b x) (B : SchemeChart G b x')
    {V V' W W' : Set (space G b)} (hV : V ⊆ A.domain) (hV' : V' ⊆ B.domain)
    (hst : Stable A V) (hst' : Stable B V') (ho : IsOpen V) (ho' : IsOpen V')
    (hw : W ⊆ saturation G b V) (hw' : W' ⊆ saturation G b V')
    [Etale (source G).hom] [UniversallyClosed (endpoints G).hom] [CompactSpace (Orbit G b)]

instance space_metrizable (G : GroupoidScheme S) [IsSFT G.objects.hom] (b : S.pt ℂ) :
    MetrizableSpace (space G b) :=
  (Betti.AnRegular.assembled.regular _ b).metrizable

theorem compactAt_extend (e : V ⊆ V') (j : W ⊆ W') (hback : V' ∩ W ⊆ V) :
    (compactPush (openInclusion e)
      (isOpenEmbedding_openInclusion e ho).isLocalHomeomorph).comp (compactAt A hV hst ho hw) =
      (compactAt B hV' hst' ho' hw').comp (Sections.extend _ _ j) := by
  refine Cx.Hom.ext fun i z => compactPush_eq (openInclusion e)
    (isOpenEmbedding_openInclusion e ho)
    ((compactAt A hV hst ho hw).f i z)
    ((compactAt B hV' hst' ho' hw').f i ((Sections.extend _ _ j).f i z)) ?_ ?_
  · rw [val_compactAt, val_compactAt, Sections.forget_extend, ← pull_comp_apply]
    rfl
  · rw [val_compactAt, Sections.forget_extend]
    intro v hv
    have hm := Sections.support_forget _ _ z (support_pull (incl V') _ hv)
    exact ⟨⟨v,hback ⟨v.property,hm⟩⟩,rfl⟩

theorem compactAt_extend_H (e : V ⊆ V') (j : W ⊆ W') (hback : V' ∩ W ⊆ V)
    (z : (Sections.compacts (src G b) (tgt G b) W).H i) :
    (compactPush (openInclusion e) (isOpenEmbedding_openInclusion e ho).isLocalHomeomorph).H i
      ((compactAt A hV hst ho hw).H i z) =
      (compactAt B hV' hst' ho' hw').H i ((Sections.extend _ _ j).H i z) :=
  DFunLike.congr_fun (by
    rw [← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
      compactAt_extend A B hV hV' hst hst' ho ho' hw hw' e j hback] :
    ((compactPush (openInclusion e) (isOpenEmbedding_openInclusion e ho).isLocalHomeomorph).H i).comp
      ((compactAt A hV hst ho hw).H i) =
    ((compactAt B hV' hst' ho' hw').H i).comp ((Sections.extend _ _ j).H i)) z

end StackMHS.Betti.GermSum.Slice
