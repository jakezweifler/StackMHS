module

public import StackMHS.Duality.GermSliceChart

/-!
# Properness of open maps of constant finite degree

Separate one fiber into disjoint open neighborhoods. Near its image
point each neighborhood meets every fiber. Equality of the finite
cardinalities forces these neighborhoods to exhaust the nearby fibers.
-/

@[expose] public noncomputable section

open Set Topology

namespace StackMHS.Betti.GermSum.Slice

theorem proper_of_fiber_equiv {X Y T : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [Finite T] (f : X → Y) (hc : Continuous f) (ho : IsOpenMap f)
    (he : ∀ y, Nonempty ({x : X // f x = y} ≃ T)) : IsProperMap f := by
  have hfin (y : Y) : (f ⁻¹' {y}).Finite :=
    Set.finite_coe_iff.mp (Finite.of_equiv T (he y).some.symm)
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hc, ?_, fun y => (hfin y).isCompact⟩
  intro C hC
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨U, hu, hd⟩ := (hfin y).t2_separation
  let F (b : Y) := {x : X // f x = b}
  have (b : Y) : Finite (F b) := Finite.of_equiv T (he b).some.symm
  let V := ⋂ t : F y, f '' (U t.val ∩ Cᶜ)
  refine ⟨V, ?_, isOpen_iInter_of_finite (fun t => ho _ ((hu t.val).2.inter hC.isOpen_compl)),
    mem_iInter.mpr fun t => ⟨t.val, ⟨(hu t.val).1, fun h => hy ⟨_, h, t.property⟩⟩, t.property⟩⟩
  intro b hb
  have h (t : F y) : ∃ u : F b, u.val ∈ U t.val ∩ Cᶜ := by
    obtain ⟨u, hu, e⟩ := mem_iInter.mp hb t
    exact ⟨⟨u, e⟩, hu⟩
  choose g hg using h
  have hinj : Function.Injective g := by
    intro t r h
    by_contra ne
    have d : Disjoint (U t.val) (U r.val) :=
      hd (show t.val ∈ f ⁻¹' {y} from t.property) (show r.val ∈ f ⁻¹' {y} from r.property)
        (fun e => ne (Subtype.ext e))
    exact Set.disjoint_left.mp d (hg t).1 (h.symm ▸ (hg r).1)
  have hsur : Function.Surjective g :=
    (Finite.injective_iff_surjective_of_equiv ((he y).some.trans (he b).some.symm)).mp hinj
  rintro ⟨x, hx, e⟩
  obtain ⟨t, ht⟩ := hsur ⟨x, e⟩
  have : (g t).val = x := congrArg Subtype.val ht
  exact (hg t).2 (this.symm ▸ hx)

end StackMHS.Betti.GermSum.Slice
