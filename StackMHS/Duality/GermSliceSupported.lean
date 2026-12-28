module

public import StackMHS.Duality.GermSliceOrdinary
public import StackMHS.Duality.GermSliceProper
import StackMHS.Betti.Finiteness

/-!
# Extension by zero for invariant compact supports on a slice

Given a fixed cochain supported on a compact subset of the slice,
first extend its ordinary cochain. Inside the saturation its support
is precisely the saturation of the original compact support. The latter
is closed, so these germs patch with zero outside the saturation.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence

namespace StackMHS.Betti.GermSum.Slice

variable {i : ℤ}

section Cut

variable {X R : Type} [TopologicalSpace X] [TopologicalSpace R] [MetrizableSpace X]
    (s t : C(R,X)) {W : Set X}

theorem cut_section (ho : IsOpen W) (hi : ∀ a, s a ∈ W ↔ t a ∈ W)
    {c : (cochains X).E i} (hc : c ∈ Sections.fixed s t i)
    (hcl : IsClosed (support c ∩ W)) :
    ∃ z : (Sections.compacts s t W).E i, ∀ x ∈ W,
      (eval x).f i ((Sections.forget _ _ _).f i z) = (eval x).f i c := by
  classical
  let a := fun x : X => if x ∈ W then (eval x).f i c else 0
  have ha : ∀ x, ∃ d : (cochains X).E i, ∀ᶠ y in 𝓝 x, (eval y).f i d = a y := by
    intro x
    by_cases hx : x ∈ W
    · exact ⟨c,(ho.eventually_mem hx).mono fun y hy => (ite_eq_left hy).symm⟩
    · refine ⟨0,(hcl.isOpen_compl.eventually_mem (show x ∉ support c ∩ W from
        fun he => hx he.2)).mono fun y hy => ?_⟩
      rw [map_zero]
      by_cases hw : y ∈ W
      · exact ((notMem_support _ _).mp (fun hm => hy ⟨hm,hw⟩)).symm.trans (ite_eq_left hw).symm
      · exact (ite_eq_right hw).symm
  obtain ⟨d,hd⟩ := exists_of_local a ha
  have hfix : d ∈ Sections.fixed s t i := by
    apply (Sections.mem_fixed _ _ _).mpr
    apply GermSum.ext
    intro r
    rw [eval_pull, eval_pull, hd, hd]
    by_cases hr : s r ∈ W
    · simp only [a, ite_eq_left hr, ite_eq_left ((hi r).mp hr)]
      rw [← eval_pull, ← eval_pull, (Sections.mem_fixed _ _ _).mp hc]
    · simp only [a, ite_eq_right hr, ite_eq_right (mt (hi r).mpr hr), map_zero]
  have hsup : support d ⊆ W := by
    intro x hx
    by_contra hn
    exact hx ((hd x).trans (ite_eq_right hn))
  exact ⟨(Sections.supported _ _ _).sub ((Sections.fixed _ _).sub d hfix)
    ((Sections.mem_supported _ _ _ _).mpr hsup), fun x hx => (hd x).trans (ite_eq_left hx)⟩

end Cut

variable {S : Scheme.{0}} {G : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : S.pt ℂ}
    {x : space G b} (A : SchemeChart G b x)
    {V : Set (space G b)} (hV : V ⊆ A.domain) (hst : Stable A V)
    [Etale (source G).hom] [UniversallyClosed (endpoints G).hom]

omit [UniversallyClosed (endpoints G).hom] in
theorem support_saturation (ho : IsOpen V) {c : (cochains (space G b)).E i}
    (hc : c ∈ Sections.fixed (src G b) (tgt G b) i) :
    support c ∩ saturation G b V =
      saturation G b ((incl V) '' support ((pull (incl V)).f i c)) := by
  rw [support_pull_eq _ ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph]
  ext u
  constructor
  · rintro ⟨hu,v,hv,he⟩
    exact ⟨v,⟨⟨v,hv⟩,support_orbit hc u v he.symm hu,rfl⟩,he⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,he⟩
    exact ⟨support_orbit hc _ _ he hv,_,v.property,he⟩

theorem extend_compact (ho : IsOpen V) (z : (compact V).E i)
    (hz : ∀ g, (compactAction (action A hV hst) g).f i z = z) :
    ∃ y : (Sections.compacts (src G b) (tgt G b) (saturation G b V)).E i,
      (pull (incl V)).f i ((Sections.forget _ _ _).f i y) = (val V).f i z := by
  have : MetrizableSpace (space G b) := (Betti.AnRegular.assembled.regular _ b).metrizable
  have := t2Space_orbit G b
  obtain ⟨y,hy⟩ := extend_fixed A hV hst ((val V).f i z)
    (fun g => congrArg ((val V).f i) (hz g))
  have hfix : (Sections.val _ _).f i y ∈ Sections.fixed (src G b) (tgt G b) i :=
    (Sections.fixed (src G b) (tgt G b)).val_mem y
  have hcl : IsClosed (support ((Sections.val _ _).f i y) ∩ saturation G b V) := by
    rw [support_saturation ho hfix,hy]
    have hc := ((compact_val z).image (incl V).continuous).image (isQuotientMap_orbit G b).continuous
    exact hc.isClosed.preimage (isQuotientMap_orbit G b).continuous
  have hopen : IsOpen (saturation G b V) :=
    ((isOpenQuotientMap_orbit G b).isOpenMap _ ho).preimage (isQuotientMap_orbit G b).continuous
  have hi : ∀ a, src G b a ∈ saturation G b V ↔ tgt G b a ∈ saturation G b V := by
    intro a
    exact Iff.of_eq (congrArg (· ∈ orbit G b '' V) (orbit_source G b a))
  obtain ⟨u,hu⟩ := cut_section _ _ hopen hi hfix hcl
  refine ⟨u,?_⟩
  rw [← hy]
  apply GermSum.ext
  intro v
  rw [eval_pull, eval_pull, hu _ (mem_image_of_mem _ v.property)]

variable [CompactSpace (Orbit G b)]

/-- Restriction to the chart with compact support on the chart itself. -/
def compactMap (ho : IsOpen V) :
    Sections.compacts (src G b) (tgt G b) (saturation G b V) ⟶ₖ compact V :=
  (compactSupport V).lift
    ((pull (incl V)).comp (Sections.forget (src G b) (tgt G b) (saturation G b V))) (by
      intro i c
      rw [mem_compactSupport,Cx.Hom.comp_f,AddMonoidHom.comp_apply,
        support_pull_eq _ ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph]
      exact compact_over A hV hst ho (isClosed_support _) (Sections.support_forget _ _ c)
        (support_orbit ((Sections.fixed _ _).val_mem ((Sections.supported _ _ _).val c))))

theorem val_compactMap (ho : IsOpen V)
    (z : (Sections.compacts (src G b) (tgt G b) (saturation G b V)).E i) :
    (val V).f i ((compactMap A hV hst ho).f i z) =
      (pull (incl V)).f i ((Sections.forget _ _ _).f i z) := rfl

theorem compactMap_injective (ho : IsOpen V) (i : ℤ) :
    Function.Injective ((compactMap A hV hst ho).f i) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  have he := congrArg ((val V).f i) hy
  rw [val_compactMap,map_zero] at he
  apply Sections.forget_injective _ _ _ _
  rw [map_zero]
  apply GermSum.ext
  intro u
  rw [map_zero]
  apply (notMem_support _ _).mp
  intro hu
  obtain ⟨v,hv,e⟩ := Sections.support_forget _ _ y hu
  have hv' := support_orbit ((Sections.fixed _ _).val_mem ((Sections.supported _ _ _).val y))
    u v e.symm hu
  have hm : (⟨v,hv⟩ : V) ∈ support ((pull (incl V)).f i ((Sections.forget _ _ _).f i y)) := by
    rw [support_pull_eq _ ho.isOpenEmbedding_subtypeVal.isLocalHomeomorph]
    exact hv'
  rw [he, support_zero] at hm
  exact hm

theorem compactMap_range (ho : IsOpen V) (i : ℤ) (z : (compact V).E i) :
    (∀ g, (compactAction (action A hV hst) g).f i z = z) ↔
      ∃ y, (compactMap A hV hst ho).f i y = z := by
  constructor
  · intro hz
    obtain ⟨y,hy⟩ := extend_compact A hV hst ho z hz
    exact ⟨y,(compactSupport V).val_ext hy⟩
  · rintro ⟨y,rfl⟩ g
    exact (compactSupport V).val_ext (pull_fixed A hV hst
      ((Sections.fixed _ _).val_mem ((Sections.supported _ _ _).val y)) g)

/-- Supported cohomology on the orbit open is the invariant part of the
compactly supported cohomology on its finite chart. -/
def compactEquiv (ho : IsOpen V) (i : ℤ) :
    (Sections.compacts (src G b) (tgt G b) (saturation G b V)).H i ≃ₗ[ℚ]
      fixedCompact (action A hV hst) i :=
  fixedHEquiv _ (compactAction_mul _) _ (compactMap_injective A hV hst ho)
    (compactMap_range A hV hst ho) i

end StackMHS.Betti.GermSum.Slice
