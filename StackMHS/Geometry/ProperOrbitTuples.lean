module

public import StackMHS.Geometry.ProperOrbit
public import StackMHS.Betti.Point.Power
public import StackMHS.Betti.Point.Residue
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleDiagonalComplement
public import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.EtaleUniversallyBounded

/-!
# Finite enumerations of orbits

An étale source on a quasi-compact arrow scheme bounds the number
of points in each orbit, even if its degree jumps. This permits a
compactness test using a single finite power of a compactification.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids Topology

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom]
    [IsSFT G.arrows.hom] (s : S.pt ℂ)

private theorem bounded_source [Etale (source G).hom] [CompactSpace (arrows G).X] :
    ∃ n : ℕ, ∀ x : (objects G).pt s,
      Cardinal.mk {a : (arrows G).pt s // (source G).pt a = x} ≤ n := by
  let f := source G
  obtain ⟨n, hn⟩ := exists_nat_boundsFiberDegrees_of_etale_of_compactSpace (source G).hom
  have hb := ((etale_boundsFiberDegrees_tfae (source G).hom n).out 1 2).mp hn
  refine ⟨n, fun x => ?_⟩
  let A := {a : (arrows G).pt s // f.pt a = x}
  let Z := pullback x.val.hom f.hom
  let p : Z ⟶ Sp ℂ := pullback.fst x.val.hom f.hom
  let q : Z ⟶ (arrows G).X := pullback.snd x.val.hom f.hom
  let r (a : A) : Z.pt ℂ :=
    ⟨pullback.lift (𝟙 (Sp ℂ)) a.val.val.hom
      ((Category.id_comp _).trans (congrArg (fun y => y.val.hom) a.property).symm)⟩
  have hp (a : A) : p.pt (r a) = Sp.pt (RingHom.id ℂ) := by
    apply Scheme.pt.ext
    rw [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id]
    exact pullback.lift_fst _ _ _
  have hq (a : A) : q.pt (r a) = a.val.val :=
    Scheme.pt.ext (pullback.lift_snd _ _ _)
  refine le_trans (Cardinal.mk_le_of_injective (f := fun a : A => (r a).support) ?_)
    (hb ℂ x.val.hom)
  intro a b e
  have he := Scheme.pt.rational_ext p (hp a) (hp b) e
  exact Subtype.ext (Subtype.ext ((hq a).symm.trans ((congrArg q.pt he).trans (hq b))))

/-- A single length suffices to list each orbit, allowing repetitions. -/
theorem exists_orbit_enumeration [Etale (source G).hom] [CompactSpace (arrows G).X] :
    ∃ n : ℕ, ∀ x : (objects G).pt s, ∃ y : Fin n → (objects G).pt s,
      ∀ z, orbit G s x = orbit G s z ↔ z ∈ Set.range y := by
  obtain ⟨n, hn⟩ := bounded_source G s
  refine ⟨n, fun x => ?_⟩
  let A := {a : (arrows G).pt s // (source G).pt a = x}
  have : Nonempty A := by
    obtain ⟨a, h, _⟩ := (orbit_eq_iff G s).mp (rfl : orbit G s x = orbit G s x)
    exact ⟨a, h⟩
  have h : Cardinal.mk A ≤ Cardinal.mk (Fin n) :=
    (hn x).trans_eq (Cardinal.mk_fin n).symm
  obtain ⟨i⟩ := (Cardinal.le_def _ _).mp h
  let b := Function.invFun i
  refine ⟨fun k => (target G).pt (b k).val, fun z => ?_⟩
  constructor
  · intro e
    obtain ⟨a, ha, rfl⟩ := (orbit_eq_iff G s).mp e
    refine ⟨i ⟨a, ha⟩, ?_⟩
    exact congrArg (fun u : A => (target G).pt u.val) (Function.leftInverse_invFun i.injective ⟨a, ha⟩)
  · rintro ⟨k, rfl⟩
    exact (orbit_eq_iff G s).mpr ⟨(b k).val, (b k).property, rfl⟩

variable {P : SFT S} (j : objects G ⟶ P)

/-- Suppose a closed locus in the power of a proper compactification
contains an enumeration of each orbit and meets the chart in at
least one coordinate at every point. Then the orbit space is compact. -/
theorem compactSpace_orbit_of_tuples [IsOpenImmersion j.hom] [IsProper P.π]
    (n : ℕ) (C : Set (P.power n).X) (hC : IsClosed C)
    (hin : ∀ z ∈ C, ∃ i : Fin n, (P.powerProj i).hom z ∈ Set.range j.hom)
    (hrep : ∀ x : (objects G).pt s, ∃ y : Fin n → (objects G).pt s,
      (SFT.powerPt (fun i => j.pt (y i))).val.support ∈ C ∧
      ∀ i, orbit G s x = orbit G s (y i)) :
    CompactSpace (Orbit G s) := by
  have : IsProper (P.power n).π :=
    SFT.power_property (@IsProper : MorphismProperty Scheme.{0}) (inferInstanceAs (IsProper P.π)) n
  have : CompactSpace ((P.power n).pt s) :=
    inferInstanceAs (CompactSpace ((P.power n).π.An s))
  let D : Set ((P.power n).pt s) := {z | z.val.support ∈ C}
  have hD : IsCompact D :=
    (hC.preimage (Scheme.pt.continuous_support.comp continuous_subtypeVal)).isCompact
  constructor
  rw [isCompact_iff_finite_subcover]
  intro ι V ho hcov
  let W (i : ι) := ⋃ k : Fin n, (P.powerProj k).pt ⁻¹'
    (j.pt '' (orbit G s ⁻¹' V i))
  have hw (i : ι) : IsOpen (W i) :=
    isOpen_iUnion fun k => ((j.isOpenEmbedding_pt s).isOpenMap _
      ((ho i).preimage (isQuotientMap_orbit G s).continuous)).preimage
        ((P.powerProj k).continuous_pt s)
  have hd : D ⊆ ⋃ i, W i := by
    intro z hz
    obtain ⟨k, hk⟩ := hin z.val.support hz
    have he : (P.powerProj k).pt z ∈ Set.range j.pt := by
      rw [j.mem_range_analytic_pt, SFT.pt_val, Scheme.pt.support_pt]
      exact hk
    obtain ⟨a, ha⟩ := he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (orbit G s a)))
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, a, hi, ha⟩⟩
  obtain ⟨I, hI⟩ := hD.elim_finite_subcover W hw hd
  refine ⟨I, fun q _ => ?_⟩
  obtain ⟨x, rfl⟩ := (isQuotientMap_orbit G s).surjective q
  obtain ⟨y, hy, e⟩ := hrep x
  obtain ⟨i, hi, hw⟩ := Set.mem_iUnion₂.mp (hI hy)
  obtain ⟨k, a, ha, he⟩ := Set.mem_iUnion.mp hw
  rw [SFT.powerPt_proj] at he
  obtain rfl := (j.isOpenEmbedding_pt s).injective he
  exact Set.mem_iUnion₂.mpr ⟨i, hi, e k ▸ ha⟩

end StackMHS.Descent.Groupoid
