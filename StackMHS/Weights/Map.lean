module

public import StackMHS.Weights.Degeneration

/-!
# Applying exact functors to spectral sequences

The canonical comparison of homology with exact functors gives the
next-page isomorphism of a mapped spectral sequence. In particular we
can forget to rational vector spaces, or keep a single weight grade.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS.Weights

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

section Map

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology]

/-- Apply an exact functor to all pages and to their transition isomorphisms. -/
def mapPages (E : SpectralSequence C c r₀) : SpectralSequence D c r₀ where
  page r hr := (F.mapHomologicalComplex (c r)).obj (E.page r)
  iso r s i hrs hr := mapHomologyIso F (E.page r) i ≪≫ F.mapIso (E.iso r s i)

/-- Exact functors act functorially on morphisms of spectral sequences. -/
def mapSpectralSequence (c : ℤ → ComplexShape κ) (r₀ : ℤ) :
    SpectralSequence C c r₀ ⥤ SpectralSequence D c r₀ where
  obj E := mapPages F E
  map {E E'} φ :=
    { hom r hr := (F.mapHomologicalComplex (c r)).map (φ.hom r)
      comm r s i hrs hr := by
        dsimp only [mapPages, Iso.trans_hom, Functor.mapIso_hom]
        rw [mapHomologyIso_naturality_assoc, ← F.map_comp, φ.comm r s i, F.map_comp]
        exact (Category.assoc _ _ _).symm }
  map_id E := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact (F.mapHomologicalComplex (c r)).map_id _
  map_comp f g := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact (F.mapHomologicalComplex (c r)).map_comp (f.hom r) (g.hom r)

/-- Natural transformations between exact functors act on spectral sequences.
For example `weightι` induces the inclusion from the weight spectral subsequence. -/
def mapSpectralSequenceNatTrans {F G : C ⥤ D}
    [F.Additive] [G.Additive] [F.PreservesHomology] [G.PreservesHomology]
    (τ : F ⟶ G) (c : ℤ → ComplexShape κ) (r₀ : ℤ) :
    mapSpectralSequence F c r₀ ⟶ mapSpectralSequence G c r₀ where
  app E :=
    { hom r hr := (τ.mapHomologicalComplex (c r)).app (E.page r)
      comm r s i hrs hr := by
        dsimp only [mapSpectralSequence, mapPages, Iso.trans_hom, Functor.mapIso_hom]
        rw [mapHomologyIso_naturality_functor, Category.assoc, Category.assoc,
          Iso.inv_hom_id_assoc, ← τ.naturality, Category.assoc]
        rfl }
  naturality E E' φ := by
    apply SpectralSequence.hom_ext
    intro r hr
    exact (τ.mapHomologicalComplex (c r)).naturality (φ.hom r)

variable {E : SpectralSequence C c r₀} {s : ℤ} {hs : r₀ ≤ s}

theorem DegeneratesAt.map (h : DegeneratesAt E s hs) : DegeneratesAt (mapPages F E) s hs := by
  intro r hr i j
  change F.map ((E.page r).d i j) = 0
  rw [h r hr i j, F.map_zero]

theorem degeneratesAt_map_iff [F.Faithful] :
    DegeneratesAt (mapPages F E) s hs ↔ DegeneratesAt E s hs := by
  refine ⟨?_, fun h => h.map F⟩
  intro h r hr i j
  apply F.map_injective
  rw [F.map_zero]
  exact h r hr i j

end Map

section WeightRow

open MHSCat

variable (E : SpectralSequence MHSCat.{u} c r₀) (i : κ) {w : ℤ}
  (hi : ((E.page r₀).X i).str.IsPure w)

include hi in
/-- The graded spectral sequence only sees terms of its own weight. -/
theorem isZero_grWeight_page (n : ℤ) (hne : n ≠ w) (r : ℤ) (hr : r₀ ≤ r := by omega) :
    IsZero (((mapPages (grWeight n) E).page r hr).X i) :=
  (isPure_iff_grWeight_zero _ _).mp (isPure_page E i hi r) n hne

include hi in
theorem isZero_weight_page (n : ℤ) (hn : n < w) (r : ℤ) (hr : r₀ ≤ r := by omega) :
    IsZero (((mapPages (weight n) E).page r hr).X i) :=
  (isZero_weight_iff _ _).mpr ((isPure_page E i hi r).below n hn)

/-- In the first quadrant the weight-zero subspectral sequence is supported on row zero. -/
theorem isZero_weightZero_off_row (E : CohomologicalSpectralSequenceNat MHSCat.{u} r₀)
    (h : ∀ j, ((E.page r₀).X j).str.IsPure j.2)
    (j : ℕ × ℕ) (hj : 0 < j.2) (r : ℤ) (hr : r₀ ≤ r := by omega) :
    IsZero (((mapPages (weight 0) E).page r hr).X j) :=
  isZero_weight_page E j (h j) 0 (by omega) r

end WeightRow

end StackMHS.Weights
