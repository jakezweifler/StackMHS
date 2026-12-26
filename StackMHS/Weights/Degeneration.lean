module

public import StackMHS.Weights.Purity
public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Degeneration of spectral sequences by weights

A pure term on one page forces purity of the same weight at that position on
all later pages, since homology is a subquotient. Hence a differential whose
shape changes that weight is zero. For a cohomological spectral sequence
with rows of weight q, this proves degeneration at E₂. This is the weight
argument of Deligne, *Théorie de Hodge II*, §3.2.

The input is a spectral sequence in rational mixed Hodge structures and a
purity assertion on its starting page. Construction of a geometric spectral
sequence and identification of its abutment are separate problems.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace StackMHS.Weights

variable {κ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

section StablePages

variable {C : Type*} [Category* C] [Abelian C] {E E' : SpectralSequence C c r₀}

/-- A spectral sequence degenerates at page s if all differentials from
that page onwards vanish. The index s must be at or after the first page. -/
def DegeneratesAt (E : SpectralSequence C c r₀) (s : ℤ) (hs : r₀ ≤ s := by omega) : Prop :=
  ∀ r (hr : s ≤ r) i j, (E.page r (hs.trans hr)).d i j = 0

namespace DegeneratesAt

variable {s : ℤ} {hs : r₀ ≤ s} (h : DegeneratesAt E s hs)
  (h' : DegeneratesAt E' s hs)

include h in
/-- The canonical identification with the next page when the differentials vanish. -/
def stepIso (r : ℤ) (i : κ) (hr : s ≤ r := by omega) :
    (E.page r).X i ≅ (E.page (r + 1)).X i :=
  ((E.page r).iCyclesIso i _ rfl (h r hr i _)).symm ≪≫
    (E.page r).isoHomologyπ _ i rfl (h r hr _ i) ≪≫ E.iso r (r + 1) i

include h h' in
@[reassoc]
theorem stepIso_naturality (φ : E ⟶ E') (r : ℤ) (i : κ) (hr : s ≤ r := by omega) :
    (φ.hom r).f i ≫ (h'.stepIso r i).hom =
      (h.stepIso r i).hom ≫ (φ.hom (r + 1)).f i := by
  have := (E.page r).isIso_iCycles i _ rfl (h r hr i _)
  rw [← cancel_epi ((E.page r).iCycles i)]
  simp only [stepIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.isoHomologyπ_hom,
    ← HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.iCyclesIso_hom_inv_id_assoc,
    Category.assoc, ← HomologicalComplex.homologyπ_naturality_assoc]
  rw [φ.comm r (r + 1) i]

include h in
/-- Canonically identify the stable page with any later page, object by object. -/
def stableIso (r : ℤ) (i : κ) (hr : s ≤ r := by omega) :
    (E.page s).X i ≅ (E.page r).X i :=
  Int.leInduction (motive := fun n hn => (E.page s).X i ≅ (E.page n (hs.trans hn)).X i)
    (Iso.refl _) (fun n hn e => e ≪≫ h.stepIso n i hn) r hr

include h h' in
@[reassoc]
theorem stableIso_naturality (φ : E ⟶ E') (r : ℤ) (i : κ) (hr : s ≤ r := by omega) :
    (φ.hom s).f i ≫ (h'.stableIso r i).hom =
      (h.stableIso r i).hom ≫ (φ.hom r).f i := by
  induction r, hr using Int.leInduction with
  | base => simp [stableIso, Int.leInduction_base]
  | succ r hr ih =>
    unfold stableIso at *
    rw [Int.leInduction_add_one _ _ r hr, Int.leInduction_add_one _ _ r hr,
      Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ih, Category.assoc, stepIso_naturality h h' φ r i hr, Category.assoc]

end DegeneratesAt

end StablePages

section Pure

variable (E : SpectralSequence MHSCat.{u} c r₀)

/-- Purity propagates at a single position regardless of all neighboring weights. -/
theorem isPure_page (i : κ) {w : ℤ} (h : ((E.page r₀).X i).str.IsPure w)
    (r : ℤ) (hr : r₀ ≤ r := by omega) : ((E.page r hr).X i).str.IsPure w := by
  induction r, hr using Int.leInduction with
  | base => exact h
  | succ r hr ih =>
    exact MHSCat.isPure_of_iso (E.iso r (r + 1) i) (MHSCat.isPure_homology (E.page r) i ih)

/-- A differential between two distinct initial weights is zero on every page. -/
theorem d_eq_zero_of_pure (i j : κ) {a b : ℤ}
    (hi : ((E.page r₀).X i).str.IsPure a) (hj : ((E.page r₀).X j).str.IsPure b)
    (hne : a ≠ b) (r : ℤ) (hr : r₀ ≤ r := by omega) : (E.page r hr).d i j = 0 :=
  MHSCat.hom_eq_zero_of_pure _ (isPure_page E i hi r) (isPure_page E j hj r) hne

/-- If every allowed differential changes weight from page s on, then E degenerates at s. -/
theorem degeneratesAt_of_pure (w : κ → ℤ) (h : ∀ i, ((E.page r₀).X i).str.IsPure (w i))
    (s : ℤ) (hrel : ∀ r, s ≤ r → ∀ i j, (c r).Rel i j → w i ≠ w j)
    (hs : r₀ ≤ s := by omega) : DegeneratesAt E s hs := by
  intro r hr i j
  by_cases hij : (c r).Rel i j
  · exact d_eq_zero_of_pure E i j (h i) (h j) (hrel r hr i j hij) r
  · exact (E.page r).shape i j hij

end Pure

/-- First quadrant cohomological spectral sequences with row q pure of weight q
degenerate at E₂. Only the initial page needs a purity proof. -/
theorem firstQuadrant_degeneration (E : CohomologicalSpectralSequenceNat MHSCat.{u} r₀)
    (h : ∀ i, ((E.page r₀).X i).str.IsPure i.2) (hr₀ : r₀ ≤ 2 := by omega) :
    DegeneratesAt E 2 hr₀ := by
  refine degeneratesAt_of_pure E (fun i => i.2) h 2 ?_ hr₀
  intro r hr i j hij
  have hq : (i.2 : ℤ) + (1 - r) = j.2 := hij.2
  omega

/-- The same criterion with arbitrary integral bidegrees. -/
theorem integral_degeneration (E : CohomologicalSpectralSequence MHSCat.{u} r₀)
    (h : ∀ i, ((E.page r₀).X i).str.IsPure i.2) (hr₀ : r₀ ≤ 2 := by omega) :
    DegeneratesAt E 2 hr₀ := by
  refine degeneratesAt_of_pure E Prod.snd h 2 ?_ hr₀
  intro r hr i j hij
  have hq : i.2 + (1 - r) = j.2 := congrArg Prod.snd hij
  omega

/-- The version with finitely many rows and arbitrary integral columns. -/
theorem finiteRows_degeneration {l : ℕ} (E : CohomologicalSpectralSequenceFin MHSCat.{u} l r₀)
    (h : ∀ i, ((E.page r₀).X i).str.IsPure i.2.val) (hr₀ : r₀ ≤ 2 := by omega) :
    DegeneratesAt E 2 hr₀ := by
  refine degeneratesAt_of_pure E (fun i => i.2.val) h 2 ?_ hr₀
  intro r hr i j hij
  have hq : (i.2.val : ℤ) + (1 - r) = j.2.val := hij.2
  omega

/-- For a first quadrant spectral sequence beginning at E₁, the cohomology
of the first differential already computes every page from E₂ onwards. -/
def firstQuadrant_homologyIso (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1)
    (h : ∀ i, ((E.page 1).X i).str.IsPure i.2) (r : ℤ) (i : ℕ × ℕ) (hr : 2 ≤ r := by omega) :
    (E.page 1).homology i ≅ (E.page r).X i :=
  E.iso 1 2 i ≪≫ (firstQuadrant_degeneration E h).stableIso r i hr

@[reassoc]
theorem firstQuadrant_homologyIso_naturality
    {E E' : CohomologicalSpectralSequenceNat MHSCat.{u} 1} (φ : E ⟶ E')
    (h : ∀ i, ((E.page 1).X i).str.IsPure i.2)
    (h' : ∀ i, ((E'.page 1).X i).str.IsPure i.2)
    (r : ℤ) (i : ℕ × ℕ) (hr : 2 ≤ r := by omega) :
    HomologicalComplex.homologyMap (φ.hom 1) i ≫ (firstQuadrant_homologyIso E' h' r i).hom =
      (firstQuadrant_homologyIso E h r i).hom ≫ (φ.hom r).f i := by
  rw [firstQuadrant_homologyIso, firstQuadrant_homologyIso, Iso.trans_hom, Iso.trans_hom,
    ← Category.assoc, φ.comm 1 2 i, Category.assoc,
    DegeneratesAt.stableIso_naturality (firstQuadrant_degeneration E h)
      (firstQuadrant_degeneration E' h') φ r i hr, Category.assoc]

end StackMHS.Weights
