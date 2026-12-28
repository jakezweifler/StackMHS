module

public import StackMHS.Geometry.ProperOrbitIncidence
public import StackMHS.Betti.Point.Sub
public import StackMHS.Betti.DenseIrreducible
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.NowhereDenseImage

/-!
# Étale families enumerating the orbits of a groupoid

Consider tuples of arrows with a common source. The condition that their
targets exhaust the orbit is closed since the omission of a target is
witnessed on an étale cover. This locus has a point over each closed
point. Its interior still dominates by quasi-finiteness.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids Topology

namespace StackMHS.Descent.Groupoid.OrbitTest

local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable (G : GroupoidScheme (Sp ℂ)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- The scheme of arrows viewed over the object scheme by the source. -/
abbrev fiber : SFT (objects G).X := ⟨(arrows G).X, (source G).hom⟩

/-- Ordered tuples of arrows with common source. -/
abbrev tuples (n : ℕ) := ((fiber G).power n).post (objects G).π

/-- The source of a tuple. -/
def base (n : ℕ) : tuples G n ⟶ objects G :=
  ⟨((fiber G).power n).π, rfl⟩

/-- The arrow in a specified position. -/
def entry {n : ℕ} (i : Fin n) : tuples G n ⟶ arrows G :=
  ⟨((fiber G).powerProj i).hom, by
    rw [← (source G).over, ← Category.assoc]
    exact ((fiber G).powerProj i).over_assoc (objects G).π⟩

@[reassoc (attr := simp)]
theorem entry_source {n : ℕ} (i : Fin n) :
    entry G i ≫ source G = base G n :=
  SFT.Hom.ext ((fiber G).powerProj i).over

variable [Etale (source G).hom]

instance (n : ℕ) : Etale (base G n).hom :=
  SFT.power_property (@Etale : MorphismProperty Scheme.{0}) (A := fiber G)
    (inferInstanceAs (Etale (source G).hom)) n

instance {n : ℕ} (i : Fin n) : Etale (entry G i).hom := by
  have : Etale ((entry G i).hom ≫ (source G).hom) := by
    rw [← SFT.comp_hom, entry_source]
    infer_instance
  exact Etale.of_comp _ (source G).hom

/-- A tuple and an extra outgoing arrow. -/
abbrev extra (n : ℕ) := (((fiber G).power n).prod (fiber G)).post (objects G).π

def forget (n : ℕ) : extra G n ⟶ tuples G n :=
  (SFT.fst ((fiber G).power n) (fiber G)).post (objects G).π

def last (n : ℕ) : extra G n ⟶ arrows G :=
  ⟨(SFT.snd ((fiber G).power n) (fiber G)).hom, by
    rw [← (source G).over, ← Category.assoc]
    exact (SFT.snd ((fiber G).power n) (fiber G)).over_assoc (objects G).π⟩

omit [Etale (source G).hom] in
theorem extra_pb (n : ℕ) :
    IsPullback (forget G n).hom (last G n).hom (base G n).hom (source G).hom :=
  SFT.prod_pb _ _

instance (n : ℕ) : Etale (forget G n).hom :=
  MorphismProperty.of_isPullback (P := @Etale) (extra_pb G n).flip inferInstance

def list (n : ℕ) : tuples G n ⟶ (objects G).power n :=
  SFT.powerLift fun i => entry G i ≫ target G

def check (n : ℕ) : extra G n ⟶ (objects G).prod ((objects G).power n) :=
  SFT.pair (last G n ≫ target G) (forget G n ≫ list G n)

/-- Tuples for which no outgoing arrow has an unlisted target. -/
def full (n : ℕ) : Set (tuples G n).X :=
  ((forget G n).hom '' ((check G n).hom ⁻¹' incidence (𝟙 (objects G)) n)ᶜ)ᶜ

theorem isClosed_full (n : ℕ) : IsClosed (full G n) :=
  ((forget G n).hom.isOpenMap _ (((isClosed_incidence (𝟙 (objects G)) n).preimage
      (check G n).hom.continuous).isOpen_compl)).isClosed_compl

theorem full_of_list (n : ℕ) (a : (tuples G n).pt s₀)
    (h : ∀ z, orbit G s₀ ((base G n).pt a) = orbit G s₀ z ↔
      z ∈ Set.range (fun i => (target G).pt ((entry G i).pt a))) :
    a.val.support ∈ full G n := by
  rintro ⟨z, hz, he⟩
  apply hz
  apply incidence_of_enumeration n G (𝟙 (objects G)) ((base G n).pt a) _ h
  · rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, check, SFT.pair_snd,
      SFT.comp_hom, Scheme.Hom.comp_apply, he, ← Scheme.pt.support_pt, ← SFT.pt_val]
    simp only [list, SFT.powerLift_pt, SFT.pt_comp, SFT.pt_id]
  · refine ⟨(last G n).hom z, ?_, ?_⟩
    · rw [← Scheme.Hom.comp_apply, ← (extra_pb G n).w, Scheme.Hom.comp_apply, he,
        SFT.pt_val, Scheme.pt.support_pt]
    · symm
      rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, check, SFT.pair_fst]
      rfl

theorem exists_full [CompactSpace (arrows G).X] :
    ∃ n : ℕ, ∀ x : (objects G).pt s₀, ∃ a : (tuples G n).pt s₀,
      a.val.support ∈ full G n ∧ (base G n).pt a = x := by
  obtain ⟨n, hn⟩ := exists_orbit_enumeration G s₀
  refine ⟨n, fun x => ?_⟩
  obtain ⟨y, hy⟩ := hn x
  have h (i : Fin n) := (orbit_eq_iff G s₀).mp ((hy (y i)).mpr ⟨i, rfl⟩)
  choose b hb hb' using h
  let c (i : Fin n) : (fiber G).pt x.val := ⟨(b i).val, congrArg Subtype.val (hb i)⟩
  let a : (tuples G n).pt s₀ := ⟨(SFT.powerPt c).val, by
    rw [SFT.post_π, Scheme.pt.pt_comp, (SFT.powerPt c).property]
    exact x.property⟩
  have ha : (base G n).pt a = x := Subtype.ext (SFT.powerPt c).property
  refine ⟨a, full_of_list G n a ?_, ha⟩
  have e (i : Fin n) : (entry G i).pt a = b i :=
    Subtype.ext (SFT.powerPt_hom_proj c i)
  simpa only [ha, e, hb'] using hy

omit [Etale (source G).hom] in
private theorem mem_incidence_iff {X : SchFT ℂ} {n : ℕ} (z : (X.prod (X.power n)).pt s₀)
    (h : z.val.support ∈ incidence (𝟙 X) n) :
    ∃ i : Fin n, (SFT.fst _ _).pt z = (X.powerProj i).pt ((SFT.snd _ _).pt z) := by
  obtain ⟨i, y, hy⟩ := Set.mem_iUnion.mp h
  refine ⟨i, Subtype.ext (Scheme.pt.rational_ext X.π ((SFT.fst _ _).pt z).property
    ((X.powerProj i).pt ((SFT.snd _ _).pt z)).property ?_)⟩
  have h₁ : coordinatePair (𝟙 X) n i ≫ SFT.fst X X = SFT.fst _ _ ≫ 𝟙 X :=
    SFT.pair_fst _ _
  have h₂ : coordinatePair (𝟙 X) n i ≫ SFT.snd X X = SFT.snd _ _ ≫ X.powerProj i :=
    SFT.pair_snd _ _
  rw [← SFT.pt_comp, ← Category.comp_id (SFT.fst X (X.power n)), ← h₁, ← h₂,
    SFT.pt_val, SFT.pt_val, Scheme.pt.support_pt, Scheme.pt.support_pt, SFT.comp_hom,
    SFT.comp_hom, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ← hy]
  change pullback.fst X.π X.π _ = pullback.snd X.π X.π _
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.diagonal_fst,
    pullback.diagonal_snd]

omit [Etale (source G).hom] in
theorem list_of_full {n : ℕ} (a : (tuples G n).pt s₀) (h : a.val.support ∈ full G n)
    (b : (arrows G).pt s₀) (hb : (source G).pt b = (base G n).pt a) :
    ∃ i : Fin n, (target G).pt b = (target G).pt ((entry G i).pt a) := by
  have e : a.val.hom ≫ (base G n).hom = b.val.hom ≫ (source G).hom :=
    congrArg (fun z => z.val.hom) hb.symm
  let w : (extra G n).pt s₀ := ⟨⟨(extra_pb G n).lift _ _ e⟩, Scheme.pt.ext (by
    rw [Scheme.pt.hom_pt, ← (forget G n).over, (extra_pb G n).lift_fst_assoc]
    exact congrArg Scheme.pt.hom a.property)⟩
  have hf : (forget G n).pt w = a := Subtype.ext (Scheme.pt.ext ((extra_pb G n).lift_fst _ _ _))
  have hl : (last G n).pt w = b := Subtype.ext (Scheme.pt.ext ((extra_pb G n).lift_snd _ _ _))
  have hw : ((check G n).pt w).val.support ∈ incidence (𝟙 (objects G)) n := by
    rw [SFT.pt_val, Scheme.pt.support_pt]
    by_contra hh
    apply h
    refine ⟨w.val.support, hh, ?_⟩
    rw [← Scheme.pt.support_pt, ← SFT.pt_val, hf]
  simpa only [check, SFT.pair_pt, SFT.pt_comp, hf, hl, SFT.fst_pairPt, SFT.snd_pairPt,
    list, SFT.powerLift_pt, SFT.powerPt_proj] using mem_incidence_iff _ hw

/-- The interior of the full locus still dominates the chart. -/
theorem dense_interior [CompactSpace (arrows G).X] :
    ∃ n : ℕ, Dense ((base G n).hom '' interior (full G n)) := by
  obtain ⟨n, hn⟩ := exists_full G
  have : LocallyQuasiFinite (base G n).hom := (locallyQuasiFinite_of_etale _).2
  have h := isNowhereDense_image_of_quasiFinite (base G n).hom (frontier (full G n))
    isClosed_frontier (isClosed_frontier.isNowhereDense_iff.mpr
      (interior_frontier (isClosed_full G n)))
  have hd : Dense (closure ((base G n).hom '' frontier (full G n)))ᶜ :=
    interior_eq_empty_iff_dense_compl.mp h
  refine ⟨n, dense_iff_inter_open.mpr ?_⟩
  intro V hV hnV
  obtain ⟨x, hxV, hx⟩ := Betti.exists_pt_locallyClosed (objects G)
    (hd.inter_open_nonempty V hV hnV)
    (hV.inter isClosed_closure.isOpen_compl).isLocallyClosed
  obtain ⟨a, ha, he⟩ := hn x
  have hs : (base G n).hom a.val.support = x.val.support := by
    rw [← Scheme.pt.support_pt, ← SFT.pt_val, he]
  refine ⟨x.val.support, hxV, a.val.support, ?_, hs⟩
  by_contra hna
  exact hx (subset_closure ⟨a.val.support, ⟨subset_closure ha, hna⟩, hs⟩)

end StackMHS.Descent.Groupoid.OrbitTest
