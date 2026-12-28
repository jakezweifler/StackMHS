module

public import StackMHS.Geometry.ProperOrbitTuples
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Incidence in powers of a compactification

The closed condition on a tuple and a chart point is that the image of
that point be one of the coordinates. For a tuple enumerating an orbit
this holds on the whole algebraic fiber of the pulled-back atlas.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids

namespace StackMHS.Descent.Groupoid

local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {X T P : SchFT ℂ}

private theorem same_support {K : Type} [Field K] (x : X.pt s₀) (y : X.X.pt K)
    (h : y.support = x.val.support) :
    y = x.val.map (X.π.pt y).toRingHom := by
  have hs := ((Scheme.pt.surjective_eval_pt_iff X.π x.val).mp
    (by rw [x.property]; exact Scheme.pt.surjective_eval_id)).2
  apply Scheme.pt.ext_of_surjective_mapRes X.π hs h (Scheme.pt.support_map ..)
  rw [Scheme.pt.pt_map, x.property, Sp.pt_map, RingHom.comp_id, Sp.pt_toRingHom]

set_option maxHeartbeats 600000 in
private theorem pair_support (x : X.pt s₀) (t : T.pt s₀) (z : (X.prod T).X)
    (hx : (SFT.fst X T).hom z = x.val.support) (ht : (SFT.snd X T).hom z = t.val.support) :
    z = (SFT.pairPt x t).val.support := by
  let a := (X.prod T).X.ptRes z
  let g := ((X.prod T).π.pt a).toRingHom
  have he : a = (SFT.pairPt x t).val.map g := by
    apply (SFT.prod_pb X T).pt_ext
    · rw [Scheme.pt.pt_map, ← SFT.pt_val, SFT.fst_pairPt]
      have h := same_support x ((SFT.fst X T).hom.pt a)
        (by rw [Scheme.pt.support_pt, Scheme.pt.support_ptRes]; exact hx)
      rw [SFT.Hom.pt_over] at h
      exact h
    · rw [Scheme.pt.pt_map, ← SFT.pt_val, SFT.snd_pairPt]
      have h := same_support t ((SFT.snd X T).hom.pt a)
        (by rw [Scheme.pt.support_pt, Scheme.pt.support_ptRes]; exact ht)
      rw [SFT.Hom.pt_over] at h
      exact h
  exact (Scheme.pt.support_ptRes z).symm.trans
    ((congrArg Scheme.pt.support he).trans (Scheme.pt.support_map ..))

private theorem lift_support (f : X ⟶ T) [Etale f.hom] (x : X.X) (y : T.pt s₀)
    (h : f.hom x = y.val.support) :
    ∃ z : X.pt s₀, z.val.support = x ∧ f.pt z = y := by
  have hq : LocallyQuasiFinite f.hom := (locallyQuasiFinite_of_etale _).2
  have hy : IsClosed {y.val.support} :=
    (pointEquivClosedPoint T.π ⟨y.val.hom,
      (congrArg Scheme.pt.hom y.property).trans Sp.map_id⟩).property
  let V := f.hom ⁻¹' {y.val.support}
  let a : V := ⟨x, h⟩
  have hV : IsClosed V := hy.preimage f.hom.continuous
  have : DiscreteTopology V := (f.hom.isDiscrete_preimage_singleton y.val.support).to_subtype
  have hx : IsClosed {x} := by
    simpa only [Set.image_singleton] using
      hV.isClosedMap_subtypeVal {a} isClosed_singleton
  let z : X.pt s₀ := ⟨⟨pointOfClosedPoint X.π x hx⟩,
    Scheme.pt.ext ((pointOfClosedPoint_comp _ _ _).trans Sp.map_id.symm)⟩
  have hz : z.val.support = x := pointOfClosedPoint_apply _ _ _ _
  refine ⟨z, hz, Subtype.ext (Scheme.pt.rational_ext T.π (f.pt z).property y.property ?_)⟩
  rw [SFT.pt_val, Scheme.pt.support_pt, hz, h]

variable (j : X ⟶ P) (n : ℕ)

/-- The map recording a chart point and one coordinate. -/
def coordinatePair (i : Fin n) : X.prod (P.power n) ⟶ P.prod P :=
  SFT.pair (SFT.fst X _ ≫ j) (SFT.snd _ _ ≫ P.powerProj i)

/-- A tuple having the given chart point as a coordinate. -/
def incidence : Set (X.prod (P.power n)).X :=
  ⋃ i : Fin n, (coordinatePair j n i).hom ⁻¹' Set.range (pullback.diagonal P.π)

theorem isClosed_incidence : IsClosed (incidence j n) :=
  isClosed_iUnion_of_finite fun i =>
    (pullback.diagonal P.π).isClosedEmbedding.isClosed_range.preimage
      (coordinatePair j n i).hom.continuous

theorem coordinate_mem_of_incidence {z : (X.prod (P.power n)).X} (h : z ∈ incidence j n) :
    ∃ i : Fin n, (P.powerProj i).hom ((SFT.snd X (P.power n)).hom z) ∈ Set.range j.hom := by
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp h
  have h₁ : coordinatePair j n i ≫ SFT.fst P P = SFT.fst _ _ ≫ j :=
    SFT.pair_fst _ _
  have h₂ : coordinatePair j n i ≫ SFT.snd P P = SFT.snd _ _ ≫ P.powerProj i :=
    SFT.pair_snd _ _
  refine ⟨i, (SFT.fst X _).hom z, ?_⟩
  change (SFT.fst X _ ≫ j).hom z = (SFT.snd X _ ≫ P.powerProj i).hom z
  rw [← h₁, ← h₂, SFT.comp_hom, SFT.comp_hom, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply, ← hy]
  change pullback.fst P.π P.π _ = pullback.snd P.π P.π _
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.diagonal_fst,
    pullback.diagonal_snd]

private theorem mem_incidence (y : Fin n → X.pt s₀) (i : Fin n) :
    (SFT.pairPt (y i) (SFT.powerPt (fun l => j.pt (y l)))).val.support ∈ incidence j n := by
  let z := SFT.pairPt (y i) (SFT.powerPt (fun l => j.pt (y l)))
  have e : (coordinatePair j n i).hom.pt z.val =
      (pullback.diagonal P.π).pt (j.pt (y i)).val := by
    rw [← SFT.pt_val]
    simp only [coordinatePair, SFT.pair_pt, SFT.pt_comp, z, SFT.fst_pairPt, SFT.snd_pairPt,
      SFT.powerPt_proj]
    apply (SFT.prod_pb P P).pt_ext
    · rw [← SFT.pt_val, SFT.fst_pairPt]
      change _ = (pullback.fst P.π P.π).pt _
      rw [← Scheme.pt.pt_comp, pullback.diagonal_fst, Scheme.pt.pt_id]
    · rw [← SFT.pt_val, SFT.snd_pairPt]
      change _ = (pullback.snd P.π P.π).pt _
      rw [← Scheme.pt.pt_comp, pullback.diagonal_snd, Scheme.pt.pt_id]
  refine Set.mem_iUnion.mpr ⟨i, (j.pt (y i)).val.support, ?_⟩
  exact (Scheme.pt.support_pt ..).symm.trans
    ((congrArg Scheme.pt.support e.symm).trans (Scheme.pt.support_pt ..))

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    (j : objects G ⟶ P)

/-- A tuple enumerating the orbit contains every algebraic chart point
over its given stack point and parameter value. -/
theorem incidence_of_enumeration [Etale (source G).hom] (x : (objects G).pt s₀)
    (y : Fin n → (objects G).pt s₀) (h : ∀ z, orbit G s₀ x = orbit G s₀ z ↔ z ∈ Set.range y)
    (z : ((objects G).prod (P.power n)).X)
    (ht : (SFT.snd _ _).hom z = (SFT.powerPt (fun i => j.pt (y i))).val.support)
    (hr : ∃ r : (arrows G).X, (source G).hom r = x.val.support ∧
      (target G).hom r = (SFT.fst _ _).hom z) :
    z ∈ incidence j n := by
  obtain ⟨r, hs, hr⟩ := hr
  obtain ⟨a, ha, hs⟩ := lift_support (source G) r x hs
  obtain ⟨i, hi⟩ := (h ((target G).pt a)).mp
    ((orbit_eq_iff G s₀).mpr ⟨a, hs, rfl⟩)
  have hx : (SFT.fst _ _).hom z = (y i).val.support := by
    rw [hi, SFT.pt_val, Scheme.pt.support_pt, ha, hr]
  rw [pair_support (y i) _ z hx ht]
  exact mem_incidence j n y i

end StackMHS.Descent.Groupoid
