module

public import StackMHS.Duality.GermIntegral

/-!
# An invariant germ cocycle supported on one orbit

Average a compact orientation cocycle over the finite action of the
stabilizer. Its integral on the chart is one. Extend it to the object
space with support in the chosen orbit.
-/

@[expose] public noncomputable section

open Set Function Topology AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent.Groupoid StackMHS.Betti.OrbitSlice
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace StackMHS.Betti.GermSum.Detect

open Slice

section Average

variable {V Γ : Type} [TopologicalSpace V] [Group Γ] [Finite Γ] (ρ : Γ →* (V ≃ₜ V))
    (x : V) (hx : ∀ g, ρ g x = x) {n : ℤ}

include hx in
theorem support_average (z : (compact V).E n)
    (hz : support ((val V).f _ z) ⊆ {x}) :
    support ((val V).f _ ((reynolds (Slice.compactAction ρ)).f n z)) ⊆ {x} := by
  classical
  let _ := Fintype.ofFinite Γ
  intro y hy
  by_contra he
  refine hy ((mem_vanishing {y} _).mp ?_ y rfl)
  change (alongSubset {y}).f _ _ = 0
  have hg (g : Γ) : (alongSubset {y}).f _ ((val V).f _ ((Slice.compactAction ρ g).f n z)) = 0 := by
    apply (mem_vanishing {y} _).mpr
    intro t ht
    change t = y at ht
    subst t
    apply (notMem_support _ _).mp
    intro h
    have e : ρ g y = x := hz (support_pull (homeoMap (ρ g)) _ h)
    exact he ((ρ g).injective (e.trans (hx g).symm))
  simp only [reynolds,Cx.Hom.smul_f,Cx.Hom.sum_f,AddMonoidHom.smul_apply,
    AddMonoidHom.finsetSum_apply,map_rat_smul,map_sum,hg,Finset.sum_const_zero,smul_zero]

theorem trace_average (τ : Module.Dual ℚ ((compact V).H n))
    (ht : ∀ g a, τ ((Slice.compactAction ρ g).H n a) = τ a) (z : (compact V).H n) :
    τ ((reynolds (Slice.compactAction ρ)).H n z) = τ z := by
  classical
  let _ := Fintype.ofFinite Γ
  have hn : (Fintype.card Γ : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [reynolds,Cx.Hom.smul_H,Cx.Hom.sum_H,AddMonoidHom.smul_apply,
    AddMonoidHom.finsetSum_apply,map_smul,map_sum,ht,Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]

end Average

variable {K : Type} [Field K] {G : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] {b : (Sp K).pt ℂ}
    {x : space G b} (A : SchemeChart G b x)

abbrev center : A.domain := ⟨x,A.mem⟩

theorem stable_domain : Stable A A.domain := fun g y _ => (A.action g y).property

theorem fixed_center (g : Isotropy G b x) :
    action A Subset.rfl (stable_domain A) g (center A) = center A :=
  Subtype.ext (congrArg Subtype.val (A.fixed g))

variable [Etale (source G).hom] [UniversallyClosed (endpoints G).hom] [Smooth (objects G).π]
    {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d)

theorem chart_point (L : AffineAround (objects G) b A.domain) :
    ∃ w : (compact A.domain).E (2*d), (compact A.domain).Cycle w ∧
      support ((val A.domain).f _ w) ⊆ {center A} ∧
      (∀ g, (Slice.compactAction (action A Subset.rfl (stable_domain A)) g).f _ w = w) ∧
      L.trace A.isOpen hd ((compact A.domain).cl w) = 1 := by
  let ρ := action A Subset.rfl (stable_domain A)
  have ht : L.trace A.isOpen hd (OpenPD.compactPoint d (center A)) = 1 :=
    OpenPD.compactTrace_point (L.compactPair hd) L.lift (L.lift_open A.isOpen) _
      (L.lift_hol A.isOpen _)
  obtain ⟨c,hc,ec⟩ := Cx.cl_surj (OpenPD.orientation d (center A))
  let h := OpenPD.toCompact (isCompact_singleton (x := center A))
  let z := h.f (2*d) c
  have hz : (compact A.domain).Cycle z := hc.map h
  have ez : (compact A.domain).cl z = OpenPD.compactPoint d (center A) := by
    rw [show z = h.f _ c from rfl,← h.H_cl hc,ec]; rfl
  refine ⟨_,hz.map (reynolds (Slice.compactAction ρ)),
    support_average ρ _ (fixed_center A) z (OpenPD.support_forget c),
    reynolds_fixed _ (compactAction_mul ρ) z,?_⟩
  rw [← Cx.Hom.H_cl _ hz,trace_average,ez,ht]
  exact fun g z => L.trace_homeo A.isOpen hd (ρ g)
    (holIsoAt_action A Subset.rfl (stable_domain A) A.isOpen g) z

variable [CompactSpace (Orbit G b)] {U : Set (space G b)}

theorem orbit_point (o : IsOpen U) (s : Sections.Saturated (src G b) (tgt G b) U)
    (hx : x ∈ U) :
    ∃ (A : SchemeChart G b x) (L : AffineAround (objects G) b A.domain)
      (w : (compact A.domain).E (2*d))
      (c : (Sections.compacts (src G b) (tgt G b) U).E (2*d)),
      (compact A.domain).Cycle w ∧ support ((val A.domain).f _ w) ⊆ {center A} ∧
      L.trace A.isOpen hd ((compact A.domain).cl w) = 1 ∧
      (Sections.compacts (src G b) (tgt G b) U).Cycle c ∧
      (pull (incl A.domain)).f _ ((Sections.forget _ _ _).f _ c) = (val A.domain).f _ w ∧
      support ((Sections.forget _ _ _).f _ c) ⊆ {y | orbit G b y = orbit G b x} := by
  obtain ⟨V,hV,xV,⟨M⟩⟩ := exists_affineAround (objects G) b x
  obtain ⟨A,hA⟩ := exists_schemeChart G b x ((hV.inter o).mem_nhds ⟨xV,hx⟩)
  let L := M.shrink (hA.trans inter_subset_left)
  obtain ⟨w,hw,sw,fw,tw⟩ := chart_point A hd L
  let f := compactMap A Subset.rfl (stable_domain A) A.isOpen
  obtain ⟨z,hz⟩ := (compactMap_range A Subset.rfl (stable_domain A) A.isOpen _ w).mp fw
  change f.f _ z = w at hz
  have dz : (Sections.compacts (src G b) (tgt G b) (saturation G b A.domain)).Cycle z := by
    apply compactMap_injective A Subset.rfl (stable_domain A) A.isOpen _
    change f.f _ _ = f.f _ _
    rw [← f.comm,hz,map_zero]
    exact hw
  have sub : saturation G b A.domain ⊆ U := by
    refine Subset.trans ?_ (saturated_iff.mp s).subset
    exact preimage_mono (image_mono (hA.trans inter_subset_right))
  have eq : (pull (incl A.domain)).f _ ((Sections.forget _ _ _).f _ z) =
      (val A.domain).f _ w := congrArg ((val A.domain).f _) hz
  refine ⟨A,L,w,_,hw,sw,tw,dz.map (Sections.extend _ _ sub),eq,?_⟩
  intro y hy
  have hfix := (Sections.fixed _ _).val_mem ((Sections.supported _ _ _).val z)
  have he : y ∈ support ((Sections.forget _ _ _).f _ z) ∩ saturation G b A.domain :=
    ⟨hy,Sections.support_forget _ _ z hy⟩
  erw [support_saturation A.isOpen hfix,eq] at he
  obtain ⟨_,⟨a,ha,rfl⟩,e⟩ := he
  have ea : a = center A := sw ha
  subst a
  exact e.symm

end StackMHS.Betti.GermSum.Detect
