module

public import StackMHS.Geometry.OrbitTestListing
public import StackMHS.Geometry.Compactification
public import StackMHS.Betti.DenseAnalytic
public import StackMHS.Geometry.Smooth.Criterion

/-!
# Compactifying the tuple family

Resolve the graph of the coordinates and transitions in the finite
product of projective compactifications. A compact set meeting every
orbit in the chart forces at least one object coordinate to stay in the
chart at each point of this smooth projective model.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open OAI.NumberTheory.Transcendence

namespace StackMHS.Descent.Groupoid.OrbitTest

local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {G : GroupoidScheme (Sp ℂ)} [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- Simultaneous smooth projective model of the chart maps and transition maps. -/
structure Model (E : Listing G) where
  P : Compactification (objects G)
  Q : Compactification (arrows G)
  Y : SchFT ℂ
  [projective : IsProjective Y.π]
  [smooth : Smooth Y.π]
  j : E.T ⟶ Y
  [openImm : IsOpenImmersion j.hom]
  [dense : IsDominant j.hom]
  f : E.index → (Y ⟶ P.ambient)
  r : E.index → E.index → (Y ⟶ Q.ambient)
  on_f (i) : j ≫ f i = E.point i ≫ P.j
  on_r (i k) : j ≫ r i k = E.transition i k ≫ Q.j

attribute [instance] Model.projective Model.smooth Model.openImm Model.dense
attribute [reassoc (attr := simp)] Model.on_f Model.on_r

private theorem extend {T A : SchFT ℂ} [IsQuasiProjective T.π] [Smooth T.π]
    [IsProjective A.π] (d : T ⟶ A) :
    ∃ (Y : SchFT ℂ) (j : T ⟶ Y) (p : Y ⟶ A), IsProjective Y.π ∧ Smooth Y.π ∧
      IsOpenImmersion j.hom ∧ IsDominant j.hom ∧ j ≫ p = d := by
  obtain ⟨P, hp⟩ := Compactification.exists_projective T
  let F := P.ambient.prod A
  have : IsProjective F.π := SnPair.ProjectiveInputs.prod ..
  have := IsProjective.isQuasiProjective F.π
  let g := SFT.pair P.j d
  have : IsImmersion (g.hom ≫ (SFT.fst _ _).hom) := by
    rw [← SFT.comp_hom, SFT.pair_fst]
    infer_instance
  have : IsImmersion g.hom := IsImmersion.of_comp g.hom (SFT.fst _ _).hom
  obtain ⟨M, p, r⟩ := Resolution.resolve g.hom F.π (g.over.symm ▸ inferInstanceAs (Smooth T.π))
  have := r.projective_comp inferInstance
  let Y : SchFT ℂ := ⟨M.Y, M.π⟩
  let j : T ⟶ Y := ⟨M.j, M.over.trans g.over⟩
  let p' : Y ⟶ F := ⟨p, r.over⟩
  have e : j ≫ p' = g := SFT.Hom.ext r.comm
  refine ⟨Y, j, p' ≫ SFT.snd _ _, ‹IsProjective M.π›, inferInstanceAs (Smooth M.π),
    M.openImm, ⟨M.dense⟩, ?_⟩
  rw [← Category.assoc, e, SFT.pair_snd]

theorem exists_model [IsQuasiProjective (objects G).π] [IsQuasiProjective (arrows G).π]
    [Smooth (objects G).π] (E : Listing G) : Nonempty (Model E) := by
  obtain ⟨P, hP⟩ := Compactification.exists_projective (objects G)
  obtain ⟨Q, hQ⟩ := Compactification.exists_projective (arrows G)
  let n := E.n + 1
  let A := P.ambient.power n
  let B := Q.ambient.power n
  let C := B.power n
  have : IsProjective A.π := SFT.power_property (@IsProjective) (A := P.ambient) hP n
  have hB : IsProjective B.π := SFT.power_property (@IsProjective) (A := Q.ambient) hQ n
  have : IsProjective C.π := SFT.power_property (@IsProjective) (A := B) hB n
  have : IsProjective (A.prod C).π := SnPair.ProjectiveInputs.prod ..
  have := (E.point 0).smooth_π
  let f : E.T ⟶ A := SFT.powerLift fun i => E.point i ≫ P.j
  let r : E.T ⟶ C := SFT.powerLift fun i =>
    SFT.powerLift fun k => E.transition i k ≫ Q.j
  obtain ⟨Y, j, p, hp, hs, ho, hd, he⟩ := extend (SFT.pair f r)
  refine ⟨{ P := P, Q := Q, Y := Y, j := j
            f := fun i => p ≫ SFT.fst A C ≫ P.ambient.powerProj i
            r := fun i k => p ≫ SFT.snd A C ≫ B.powerProj i ≫ Q.ambient.powerProj k
            on_f := ?_, on_r := ?_ }⟩
  · intro i
    rw [← Category.assoc, he, SFT.pair_fst_assoc, SFT.powerLift_proj]
  · intro i k
    rw [← Category.assoc, he, SFT.pair_snd_assoc, SFT.powerLift_proj_assoc, SFT.powerLift_proj]

namespace Model

variable {E : Listing G} (M : Model E)

/-- Pure dimension is preserved by resolving the graph. -/
theorem rdim [Smooth (objects G).π] {d : ℕ} (hd : ∀ x, (objects G).π.rdim x = d)
    (y : M.Y.X) : M.Y.π.rdim y = d := by
  refine M.j.hom.denseRange.induction_on y
    (isClosed_eq M.Y.π.isLocallyConstant_rdim.continuous continuous_const) ?_
  intro t
  rw [← M.j.rdim_π, (E.point 0).rdim_π, hd]

/-- Locus where coordinate i stays in the object scheme. -/
def openAt (i : E.index) : M.Y.X.Opens := (M.f i).hom ⁻¹ᵁ M.P.j.hom.opensRange

theorem mem_openAt (i : E.index) (t : E.T.X) : M.j.hom t ∈ M.openAt i := by
  change (M.f i).hom (M.j.hom t) ∈ Set.range M.P.j.hom
  rw [← Scheme.Hom.comp_apply, ← SFT.comp_hom, M.on_f]
  exact Set.mem_range_self _

theorem dense_j_pt : DenseRange (M.j.pt : E.T.pt s₀ → M.Y.pt s₀) := by
  have h := Betti.dense_open_analytic M.Y.π s₀ M.j.hom.isOpenEmbedding.isOpen_range
    M.j.hom.denseRange
  exact h.mono (fun y hy => (M.j.mem_range_analytic_pt y).mpr hy)

variable [Etale (source G).hom] [CompactSpace (Orbit G s₀)]

theorem covers_pt (y : M.Y.pt s₀) : ∃ i, y.val.support ∈ M.openAt i := by
  have := locallyCompactSpace_pt (objects G) s₀
  obtain ⟨L, hc, hh⟩ := exists_compact_orbit_cover G s₀
  let K := M.P.j.pt '' L
  have hk : IsClosed K := (hc.image (M.P.j.continuous_pt s₀)).isClosed
  let D := ⋃ i, ((M.f i).pt : M.Y.pt s₀ → _) ⁻¹' K
  have hd : IsClosed D :=
    isClosed_iUnion_of_finite fun i => hk.preimage ((M.f i).continuous_pt s₀)
  have ht (t : E.T.pt s₀) : M.j.pt t ∈ D := by
    obtain ⟨a, ha, hl⟩ := hh ((E.point 0).pt t)
    obtain ⟨i, hi⟩ := E.covers t a ha
    refine Set.mem_iUnion.mpr ⟨i, (target G).pt a, interior_subset hl, ?_⟩
    rw [hi, ← SFT.pt_comp, ← SFT.pt_comp, M.on_f]
  have hy : y ∈ D := M.dense_j_pt.induction_on (p := fun z => z ∈ D) y hd ht
  obtain ⟨i, x, _, hx⟩ := Set.mem_iUnion.mp hy
  refine ⟨i, ?_⟩
  have h := (M.P.j.mem_range_analytic_pt ((M.f i).pt y)).mp ⟨x, hx⟩
  rw [SFT.pt_val, Scheme.pt.support_pt] at h
  exact h

/-- The opens where a coordinate survives cover the entire model. -/
theorem covers (y : M.Y.X) : ∃ i, y ∈ M.openAt i := by
  by_contra h
  have hc : IsClosed (⋃ i, (M.openAt i : Set M.Y.X))ᶜ :=
    (isOpen_iUnion (fun i => (M.openAt i).isOpen)).isClosed_compl
  obtain ⟨z, hz⟩ := Betti.exists_pt_locallyClosed M.Y
    ⟨y, fun e => h (Set.mem_iUnion.mp e)⟩ hc.isLocallyClosed
  exact hz (Set.mem_iUnion.mpr (M.covers_pt z))

end Model

end StackMHS.Descent.Groupoid.OrbitTest
