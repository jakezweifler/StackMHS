module

public import StackMHS.Boundary.CechTuples

/-!
# Ordered boundary cells as components of the scheme-theoretic strata

The analytic Čech level breaks up into clopen charts, one for each tuple
of labels. Each chart is the analytic fiber of the wide intersection.
It follows that every ordered cell is a tuple of labels together with a
path component of the corresponding stratum. All finite reindexings are
induced by restriction along the actual maps of intersections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open StackMHS.Descent.CechBaseChange StackMHS.Weights.SimplicialTower
open scoped Simplicial

namespace StackMHS.Boundary.ClosedFamily

variable {S : Scheme.{0}} {Z X : SFT S} {ι : Type} [Finite ι] (D : ClosedFamily Z ι)
  (s : S.pt ℂ) {n m : ℕ}

/-- Distinct labels determine disjoint summands in the cover arrow. -/
theorem summand_unique {i j : ι} {x : D.arrow.left.X}
    (hi : x ∈ Set.range (D.summand i).hom) (hj : x ∈ Set.range (D.summand j).hom) :
    i = j := by
  obtain ⟨a, rfl⟩ := hi
  obtain ⟨b, h⟩ := hj
  unfold summand at h
  rw [SFTSum.inclusion_hom, SFTSum.inclusion_hom, Scheme.Hom.comp_apply,
    Scheme.Hom.comp_apply] at h
  have e := (SFTSum.underlyingIso D.piece).hom.isOpenEmbedding.injective h
  exact congrArg Sigma.fst ((sigmaι_eq_iff _ _ _ _ _).mp e.symm)

theorem chart_unique {t u : Fin (n + 1) → ι} {x : (D.level n).X}
    (ht : x ∈ D.chart n t) (hu : x ∈ D.chart n u) : t = u :=
  funext fun i => D.summand_unique ((D.mem_chart n t x).mp ht i) ((D.mem_chart n u x).mp hu i)

theorem chart_clopen (t : Fin (n + 1) → ι) : IsClopen (D.chart n t : Set (D.level n).X) :=
  ⟨isClosed_iInter fun i =>
    (D.summand (t i)).hom.isClosedEmbedding.isClosed_range.preimage (D.coord n i).hom.continuous,
    (D.chart n t).isOpen⟩

section Analytic

variable [IsLocallyNoetherian S]

theorem toLevel_range (t : Fin (n + 1) → ι) :
    Set.range (D.toLevel n t).hom = (D.chart n t : Set (D.level n).X) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    rw [← D.toChart_in]
    exact ((D.toChart n t).hom y).property
  · intro hx
    refine ⟨(D.fromChart n t).hom ⟨x, hx⟩, ?_⟩
    change (D.fromChart n t ≫ D.toLevel n t).hom ⟨x, hx⟩ = x
    rw [D.fromChart_toLevel]
    rfl

theorem toLevel_an_range (t : Fin (n + 1) → ι) :
    Set.range ((D.toLevel n t).an s) =
      {x : (D.level n).pt s | x.val.support ∈ D.chart n t} := by
  ext x
  exact ((D.toLevel n t).mem_range_analytic_pt x).trans (by rw [D.toLevel_range]; rfl)

theorem toLevel_an_clopen (t : Fin (n + 1) → ι) :
    IsClopen (Set.range ((D.toLevel n t).an s)) := by
  rw [D.toLevel_an_range]
  exact (D.chart_clopen t).preimage ((D.level n).π.anSupport s).continuous

/-- Every analytic point of a Čech level belongs to a chart. -/
theorem toLevel_cover (x : (D.level n).pt s) :
    ∃ t, x ∈ Set.range ((D.toLevel n t).an s) := by
  have hx : x.val.support ∈ iSup (D.chart n) := by rw [D.charts_cover]; exact trivial
  obtain ⟨t, ht⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨t, by rw [D.toLevel_an_range]; exact ht⟩

/-- A path starting in a chart remains in that chart. -/
theorem path_range (t : Fin (n + 1) → ι) (x : (D.stratum t).pt s)
    {y : (D.level n).pt s} (p : Path ((D.toLevel n t).an s x) y) :
    ∀ a, p a ∈ Set.range ((D.toLevel n t).an s) := by
  have h : p ⁻¹' Set.range ((D.toLevel n t).an s) = Set.univ :=
    ((D.toLevel_an_clopen s t).preimage p.continuous).eq_univ
      ⟨0, show p 0 ∈ Set.range ((D.toLevel n t).an s) from ⟨x, p.source.symm⟩⟩
  exact fun a => h.ge (Set.mem_univ a)

/-- Two path components in the charts map to the same component exactly
when their labels and their components within the corresponding stratum agree. -/
theorem stratum_components_injective (n : ℕ) :
    Function.Injective (fun a : Σ t : Fin (n + 1) → ι, ZerothHomotopy ((D.stratum t).pt s) =>
      componentMap s (D.toLevel n a.1) a.2) := by
  rintro ⟨t, a⟩ ⟨u, b⟩ h
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
  obtain ⟨p⟩ : Joined ((D.toLevel n t).an s x) ((D.toLevel n u).an s y) := Quotient.exact h
  have htu : t = u := by
    have hp := D.path_range s t x p 1
    rw [p.target, D.toLevel_an_range] at hp
    have hq := Set.mem_range_self (f := (D.toLevel n u).an s) y
    rw [D.toLevel_an_range] at hq
    exact D.chart_unique hp hq
  subst u
  have he : Topology.IsEmbedding ((D.toLevel n t).an s) := (D.toLevel n t).isEmbedding_pt s
  choose q hq using D.path_range s t x p
  have hc : Continuous q :=
    he.continuous_iff.mpr (p.continuous.congr (fun i => (hq i).symm))
  exact congrArg (Sigma.mk t) <| ZerothHomotopy.sound
    ⟨⟨q, hc⟩, he.injective ((hq 0).trans p.source), he.injective ((hq 1).trans p.target)⟩

/-- Ordered (n + 1)-branch cells are precisely path components of the
ordered intersections, including the tuples with repeated labels. -/
def stratumCells (u : Z ⟶ X) (n : ℕ) :
    (Σ t : Fin (n + 1) → ι, ZerothHomotopy ((D.stratum t).pt s)) ≃
      (D.branches s u).Cell (n + 1) :=
  Equiv.ofBijective (fun a => componentMap s (D.toLevel n a.1) a.2)
    ⟨D.stratum_components_injective s n, by
      intro c
      obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective (X := (D.level n).pt s) c
      obtain ⟨t, x, rfl⟩ := D.toLevel_cover s z
      exact ⟨⟨t, .mk x⟩, rfl⟩⟩

@[simp] theorem stratumCells_apply (u : Z ⟶ X) (t : Fin (n + 1) → ι)
    (x : ZerothHomotopy ((D.stratum t).pt s)) :
    D.stratumCells s u n ⟨t, x⟩ = componentMap s (D.toLevel n t) x := rfl

end Analytic

section Reindex

private theorem summand_factor {T : SFT S} {i j : ι}
    (x : T ⟶ D.piece i) (y : T ⟶ D.piece j) (h : i = j)
    (e : x ≫ D.inc i = y ≫ D.inc j) : x ≫ D.summand i = y ≫ D.summand j := by
  subst j
  rw [(cancel_mono (D.inc i)).mp e]

/-- Reindexing the tuple of a stratum acts by the unique restriction
of the scheme-theoretic intersections over the union. -/
@[reassoc] theorem toLevel_reindex_of_eq (t : Fin (n + 1) → ι) (t' : Fin (m + 1) → ι)
    (f : Fin (m + 1) → Fin (n + 1)) (h : t ∘ f = t') (a : D.stratum t ⟶ D.stratum t')
    (ha : a ≫ D.stratumBase t' = D.stratumBase t) :
    D.toLevel n t ≫ D.reindex f = a ≫ D.toLevel m t' := by
  apply hom_ext D.arrow.hom (op ⦋m⦌)
  · change _ ≫ D.levelBase m = _ ≫ D.levelBase m
    rw [Category.assoc, D.reindex_base, D.toLevel_base, Category.assoc, D.toLevel_base, ha]
  · intro i
    change _ ≫ D.coord m i = _ ≫ D.coord m i
    rw [Category.assoc, D.reindex_coord, D.toLevel_coord, Category.assoc,
      D.toLevel_coord, ← Category.assoc]
    apply D.summand_factor _ _ (congrFun h i)
    rw [Category.assoc, D.stratumProj_inc, ha]
    exact D.stratumProj_inc t (f i)

@[reassoc] theorem toLevel_reindex (t : Fin (n + 1) → ι) (f : Fin (m + 1) → Fin (n + 1)) :
    D.toLevel n t ≫ D.reindex f =
      D.forgetTo t (t ∘ f) (Set.range_comp_subset_range f t) ≫ D.toLevel m (t ∘ f) :=
  D.toLevel_reindex_of_eq _ _ _ rfl _ (D.forgetTo_base ..)

theorem toLevel_reindex_fixed (t : Fin (n + 1) → ι) (f : Fin (n + 1) → Fin (n + 1))
    (h : t ∘ f = t) : D.toLevel n t ≫ D.reindex f = D.toLevel n t :=
  (D.toLevel_reindex_of_eq _ _ _ h (𝟙 _) (Category.id_comp _)).trans (Category.id_comp _)

variable [IsLocallyNoetherian S] (u : Z ⟶ X)

/-- All restriction maps on ordered cells are the ones on components of strata. -/
theorem stratumCells_pull (t : Fin (n + 1) → ι) (x : ZerothHomotopy ((D.stratum t).pt s))
    (f : Fin (m + 1) ↪ Fin (n + 1)) :
    (D.branches s u).pull f (D.stratumCells s u n ⟨t, x⟩) =
      D.stratumCells s u m ⟨t ∘ f,
        componentMap s (D.forgetTo t (t ∘ f) (Set.range_comp_subset_range f t)) x⟩ := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  change ZerothHomotopy.mk ((D.toLevel n t ≫ D.reindex f).an s x) = _
  rw [D.toLevel_reindex]
  rfl

/-- Augmentation of a vertex is induced by the inclusion of its piece. -/
theorem stratumCells_augmentation (t : Fin 1 → ι) (x : ZerothHomotopy ((D.stratum t).pt s)) :
    (D.branches s u).face 0 (D.stratumCells s u 0 ⟨t, x⟩) =
      componentMap s (D.stratumBase t ≫ u) x := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  change ZerothHomotopy.mk ((D.toLevel 0 t ≫ D.levelBase 0 ≫ u).an s x) = _
  rw [← Category.assoc, D.toLevel_base]
  rfl

end Reindex

section Repetitions

variable [IsLocallyNoetherian S] (u : Z ⟶ X)

/-- Permuting repeated occurrences of a label fixes the cell, including
its path component. -/
theorem stratumCells_fixed (t : Fin (n + 1) → ι) (x : ZerothHomotopy ((D.stratum t).pt s))
    (σ : Equiv.Perm (Fin (n + 1))) (h : t ∘ σ.symm = t) :
    (D.branches s u).relabel σ (D.stratumCells s u n ⟨t, x⟩) = D.stratumCells s u n ⟨t, x⟩ := by
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective x
  change ZerothHomotopy.mk ((D.toLevel n t ≫ D.reindex σ.symm).an s x) = _
  rw [D.toLevel_reindex_fixed t _ h]
  rfl

/-- Repeated labels vanish in signed coinvariants, so the surviving
generators come from intersections of distinct pieces. -/
theorem generator_eq_zero_of_repeat (t : Fin (n + 1) → ι)
    (x : ZerothHomotopy ((D.stratum t).pt s)) (ht : ¬ Function.Injective t) :
    (D.branches s u).generator (D.stratumCells s u n ⟨t, x⟩) = 0 := by
  unfold Function.Injective at ht
  push Not at ht
  obtain ⟨i, j, he, hij⟩ := ht
  refine (D.branches s u).generator_eq_zero_of_odd (Branches.permSign_swap hij)
    (D.stratumCells_fixed s u t x _ ?_)
  funext a
  by_cases hi : a = i
  · subst a; simpa using he.symm
  by_cases hj : a = j
  · subst a; simpa using he
  simp [Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Signed chains are generated by intersections indexed by injections. -/
theorem chains_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {f g : (D.branches s u).Chains (n + 1) →ₗ[ℚ] V}
    (h : ∀ t : Fin (n + 1) ↪ ι, ∀ x : ZerothHomotopy ((D.stratum t).pt s),
      f ((D.branches s u).generator (D.stratumCells s u n ⟨t, x⟩)) =
      g ((D.branches s u).generator (D.stratumCells s u n ⟨t, x⟩))) :
    f = g := by
  apply (D.branches s u).chains_ext
  intro c
  obtain ⟨⟨t, x⟩, rfl⟩ := (D.stratumCells s u n).surjective c
  by_cases ht : Function.Injective t
  · exact h ⟨t, ht⟩ x
  · rw [D.generator_eq_zero_of_repeat s u t x ht, map_zero, map_zero]

/-- The boundary complex has no chains with more branches than pieces. -/
theorem higher_chains_zero (hn : Nat.card ι < n) (x : (D.branches s u).chains.X n) :
    x = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have h : (LinearMap.id : Module.End ℚ ((D.branches s u).Chains (n + 1))) = 0 := by
      apply D.chains_ext
      intro t _
      have hle := Nat.card_le_card_of_injective t t.injective
      rw [Nat.card_fin] at hle
      omega
    exact DFunLike.congr_fun h x

theorem higher_homology_zero (hn : Nat.card ι < n)
    (x : (D.branches s u).chains.homology n) : x = 0 := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ _ x
  apply (homologyπ_eq_zero_iff _ _ _).mpr
  rw [D.higher_chains_zero s u hn ((D.branches s u).chains.iCycles n z)]
  exact Submodule.zero_mem _

end Repetitions

/-- The vanishing range also holds for cohomology of the dual complex,
without a finite-dimensionality argument. -/
theorem higher_cohomology_zero [IsLocallyNoetherian S] (u : Z ⟶ X) (hn : Nat.card ι < n)
    (x : (dualComplex (D.branches s u).chains).homology n) : x = 0 := by
  let K := dualComplex (D.branches s u).chains
  obtain ⟨z, rfl⟩ := homologyπ_surjective K n x
  apply (homologyπ_eq_zero_iff _ _ _).mpr
  have hz : K.iCycles n z = 0 := by
    apply LinearMap.ext
    intro y
    rw [D.higher_chains_zero s u hn y]
    exact map_zero _
  rw [hz]
  exact Submodule.zero_mem _

end StackMHS.Boundary.ClosedFamily
