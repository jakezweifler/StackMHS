module

public import StackMHS.Weights.Abutment

/-!
# Bottom-row comparison from a weight bound

Let E be a first-quadrant cohomological spectral sequence and F an exact
functor killing all entries above row zero on its first page. Then applying
F to the pages gives a spectral sequence supported in row zero, so it
degenerates at E₂. For any abutment H, this identifies F(H) with F of the
cohomology of the first differential in row zero.

For F = W₀, it suffices that row zero be pure of weight zero and every
positive row have strictly positive weights. The original spectral sequence
can still have nonzero higher differentials.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS.Weights

section Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- A zero term on one page stays zero on every later page. -/
theorem isZero_page {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (i : κ) (h : IsZero ((E.page r₀).X i))
    (r : ℤ) (hr : r₀ ≤ r := by omega) : IsZero ((E.page r hr).X i) := by
  induction r, hr using Int.leInduction with
  | base => exact h
  | succ r hr ih =>
    exact ((E.page r).sc i).isZero_homology_of_isZero_X₂ ih |>.of_iso (E.iso r (r + 1) i).symm

variable {E E' : CohomologicalSpectralSequenceNat C 1}

/-- The only potentially nonzero row after applying F is the bottom row. -/
abbrev KillsHigherRows (E : CohomologicalSpectralSequenceNat C 1) : Prop :=
  ∀ p q : ℕ, 0 < q → IsZero (F.obj ((E.page 1).X (p, q)))

theorem bottom_degeneration (h : KillsHigherRows F E) : DegeneratesAt (mapPages F E) 2 := by
  intro r hr i j
  by_cases hij : (ComplexShape.spectralSequenceNat (r, 1 - r)).Rel i j
  · have hq : (i.2 : ℤ) + (1 - r) = j.2 := hij.2
    exact (isZero_page (mapPages F E) i (h i.1 i.2 (by omega)) r).eq_of_src _ _
  · exact ((mapPages F E).page r).shape i j hij

theorem bottom_stableTerm_isZero (h : KillsHigherRows F E) (n j : ℕ)
    (_hj : j ≤ n) (hj : j ≠ 0) : IsZero (F.obj (stableTerm E n j)) :=
  isZero_page (mapPages F E) (diagonal n j) (h _ _ (by omega)) (n + 2)

/-- Identification of F applied to the second page with the stable term on row zero. -/
def stableBottomIso (h : KillsHigherRows F E) (n : ℕ) :
    F.obj ((E.page 2).X (n, 0)) ≅ F.obj (stableTerm E n 0) :=
  (bottom_degeneration F h).stableIso (n + 2) (n, 0)

namespace Abutment

variable {n : ℕ} {H H' : C} (A : Abutment E n H) (B : Abutment E' n H')

/-- An exact functor supported on the bottom row computes the abutment
directly from the first differential. -/
def bottomIso (h : KillsHigherRows F E) : F.obj ((E.page 1).homology (n, 0)) ≅ F.obj H :=
  F.mapIso (E.iso 1 2 (n, 0)) ≪≫
    stableBottomIso F h n ≪≫
    A.extractIso F (Nat.zero_le n) (bottom_stableTerm_isZero F h n)

@[reassoc]
theorem bottomIso_naturality (φ : A.Hom B) (h : KillsHigherRows F E)
    (h' : KillsHigherRows F E') :
    F.map (HomologicalComplex.homologyMap (φ.pages.hom 1) (n, 0)) ≫
      (B.bottomIso F h').hom =
      (A.bottomIso F h).hom ≫ F.map φ.abutment.hom := by
  have hs : F.map ((φ.pages.hom 2).f (n, 0)) ≫
      (stableBottomIso F h' n).hom =
      (stableBottomIso F h n).hom ≫
        F.map ((φ.pages.hom (n + 2)).f (n, 0)) :=
    DegeneratesAt.stableIso_naturality (bottom_degeneration F h) (bottom_degeneration F h')
      ((mapSpectralSequence F _ _).map φ.pages) (n + 2) (n, 0)
  simp only [bottomIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← F.map_comp_assoc, φ.pages.comm 1 2 (n, 0), F.map_comp, Category.assoc,
    ← Category.assoc (F.map ((φ.pages.hom 2).f (n, 0))), hs, Category.assoc]
  congr 1
  congr 1
  exact A.extractIso_naturality B F (Nat.zero_le n) (bottom_stableTerm_isZero F h n)
    φ (bottom_stableTerm_isZero F h' n)

end Abutment

end Functor

open MHSCat

variable {E E' : CohomologicalSpectralSequenceNat MHSCat.{u} 1}

/-- Only the bottom row has to be pure. -/
abbrev PureBottom (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) : Prop :=
  ∀ p : ℕ, ((E.page 1).X (p, 0)).str.IsPure 0

/-- Positive rows have weights strictly above zero. -/
abbrev PositiveHigherRows (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) : Prop :=
  ∀ p q : ℕ, 0 < q → ((E.page 1).X (p, q)).str.W 0 = ⊥

theorem killsHigherRows_weightZero (ha : PositiveHigherRows E) : KillsHigherRows (weight 0) E :=
  fun p q hq => (isZero_weight_iff _ _).mpr (ha p q hq)

namespace Abutment

variable {n : ℕ} {H H' : MHSCat.{u}} (A : Abutment E n H) (B : Abutment E' n H')
  (h₀ : PureBottom E) (ha : PositiveHigherRows E)

/-- Weight zero is determined by the cohomology of the first differential
on row zero, even if the higher rows are mixed. -/
def bottomWeightZeroIso : (E.page 1).homology (n, 0) ≅ (weight 0).obj H :=
  pureWeightIso (MHSCat.isPure_homology _ _ (h₀ n)) ≪≫
    A.bottomIso (weight 0) (killsHigherRows_weightZero ha)

@[reassoc]
theorem bottomWeightZeroIso_naturality (φ : A.Hom B) (h₀' : PureBottom E')
    (ha' : PositiveHigherRows E') :
    HomologicalComplex.homologyMap (φ.pages.hom 1) (n, 0) ≫ (B.bottomWeightZeroIso h₀' ha').hom =
      (A.bottomWeightZeroIso h₀ ha).hom ≫ (weight 0).map φ.abutment.hom := by
  simp only [bottomWeightZeroIso, Iso.trans_hom, Category.assoc]
  rw [pureWeightIso_naturality_assoc _ (MHSCat.isPure_homology _ _ (h₀ n)),
    Abutment.bottomIso_naturality (weight 0) A B φ]

/-- Rational comparison with the actual weight-zero subspace. -/
def bottomWeightZeroEquiv :
    ((MHSCat.forget.mapHomologicalComplex _).obj (E.page 1)).homology (n, 0) ≃ₗ[ℚ] H.str.W 0 :=
  (mapHomologyIso MHSCat.forget (E.page 1) (n, 0) ≪≫
    MHSCat.forget.mapIso (A.bottomWeightZeroIso h₀ ha)).toLinearEquiv

include A h₀ ha in
/-- The given bounds on E₁ exclude all negative weights on the abutment. -/
theorem bottom_weight_zero_below (i : ℤ) (hi : i < 0) : H.str.W i = ⊥ := by
  have hv (p q : ℕ) : ((E.page 1).X (p, q)).str.W i = ⊥ := by
    cases q with
    | zero => exact (h₀ _).below i hi
    | succ q =>
      exact bot_unique ((((E.page 1).X (p, q + 1)).str.monoW hi.le).trans
        (ha p _ (Nat.succ_pos q)).le)
  have hz := A.isZero_before (weight i) (le_refl (n + 1)) fun j _ =>
    isZero_page (mapPages (weight i) E) (diagonal n j) ((isZero_weight_iff _ i).mpr
      (hv (n - j) j)) (n + 2)
  have := A.top
  exact (isZero_weight_iff H i).mp
    (hz.of_iso ((weight i).mapIso (asIso (A.filtration.ι.app (n + 1)))).symm)

end Abutment

end StackMHS.Weights
