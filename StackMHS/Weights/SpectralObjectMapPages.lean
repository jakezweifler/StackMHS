module

public import StackMHS.Weights.SpectralObjectMap
-- The proof of the transition square reduces the chosen homology data,
-- whose definition depends on private proofs of the indexing inequalities.
import all Mathlib.Algebra.Homology.SpectralObject.SpectralSequence

/-!
# A morphism of spectral objects induces a morphism of spectral sequences

Use the common indexing data of the two spectral objects. Each term map is
induced by the arrow of three-term complexes of connecting morphisms.
Naturality of the kernel and its quotient gives compatibility with passage
to the next page, including at the edges of a first quadrant.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ComposableArrows

namespace StackMHS.Weights.SpectralMap

variable {C I κ : Type*} [Category* C] [Abelian C] [Preorder I]
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} {X Y Z : SpectralObject C I}
  (φ : X ⟶ Y) (data : SpectralObject.SpectralSequenceDataCore I c r₀)
  [X.HasSpectralSequence data] [Y.HasSpectralSequence data]

/-- The canonical identification of a page entry with the defining homology group. -/
abbrev canonical (X : SpectralObject C I) [X.HasSpectralSequence data]
    (r : ℤ) (hr : r₀ ≤ r) (k : κ) :=
  X.spectralSequencePageXIso data r hr k _ _ _ _ rfl rfl rfl rfl
    (data.deg k - 1) (data.deg k) (data.deg k + 1) rfl

/-- The map at one page entry. -/
def entry (r : ℤ) (hr : r₀ ≤ r) (k : κ) :
    ((X.spectralSequence data).page r hr).X k ⟶ ((Y.spectralSequence data).page r hr).X k :=
  (canonical data X r hr k).hom ≫
    term φ _ _ _ (data.deg k - 1) (data.deg k) (data.deg k + 1) ≫
      (canonical data Y r hr k).inv

section

variable (r : ℤ) (hr : r₀ ≤ r) (k : κ) (i₀ i₁ i₂ i₃ : I)
  (h₀ : i₀ = data.i₀ r k) (h₁ : i₁ = data.i₁ k)
  (h₂ : i₂ = data.i₂ k) (h₃ : i₃ = data.i₃ r k)
  (a b d : ℤ) (hb : b = data.deg k)

@[reassoc]
theorem entry_iso (hab : a + 1 = b := by omega) (hbd : b + 1 = d := by omega) :
    entry φ data r hr k ≫
        (Y.spectralSequencePageXIso data r hr k i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ a b d hb hab hbd).hom =
      (X.spectralSequencePageXIso data r hr k i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ a b d hb hab hbd).hom ≫
        term φ _ _ _ a b d hab hbd := by
  obtain rfl : a = b - 1 := by omega
  subst hbd hb h₀ h₁ h₂ h₃
  unfold entry
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
theorem iso_entry (hab : a + 1 = b := by omega) (hbd : b + 1 = d := by omega) :
    (X.spectralSequencePageXIso data r hr k i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ a b d hb hab hbd).inv ≫
        entry φ data r hr k =
      term φ _ _ _ a b d hab hbd ≫
        (Y.spectralSequencePageXIso data r hr k i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ a b d hb hab hbd).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, entry_iso .., Iso.inv_hom_id_assoc]

end

/-- A cochain map on every page. -/
@[simps]
def page (r : ℤ) (hr : r₀ ≤ r) :
    (X.spectralSequence data).page r hr ⟶ (Y.spectralSequence data).page r hr where
  f := entry φ data r hr
  comm' i j hij := by
    let f := homOfLE (data.le₀₁ r j hr)
    let g := homOfLE (data.le₁₂' j rfl (data.hc₀₂ r i j hij))
    let h := homOfLE (data.le₀₁ r i hr)
    let u := homOfLE (data.le₁₂ i)
    let v := homOfLE (data.le₂₃ r i hr)
    have hd (T : SpectralObject C I) [T.HasSpectralSequence data] :=
      T.spectralSequence_page_d_eq data r hr i j hij f g h u v
        rfl rfl rfl rfl rfl rfl (data.deg i - 1) (data.deg i)
        (data.deg i + 1) (data.deg i + 2) rfl
    rw [hd X, hd Y, entry_iso_assoc .., term_d_assoc .., Category.assoc, Category.assoc,
      iso_entry ..]

private theorem homology_iso_map {S T : ShortComplex C} (f : S ⟶ T)
    (A : S.LeftHomologyData) (B : T.LeftHomologyData)
    (k : A.K ⟶ B.K) (h : A.H ⟶ B.H)
    (hi : k ≫ B.i = A.i ≫ f.τ₂) (hπ : A.π ≫ h = k ≫ B.π) :
    ShortComplex.homologyMap f ≫ B.homologyIso.hom = A.homologyIso.hom ≫ h := by
  let γ : ShortComplex.LeftHomologyMapData f A B :=
    { φK := k
      φH := h
      commi := hi
      commπ := hπ
      commf' := by
        rw [← cancel_mono B.i, Category.assoc, hi, A.f'_i_assoc, Category.assoc, B.f'_i,
          f.comm₁₂] }
  exact γ.homologyMap_comm

section

variable (r t : ℤ) (hrt : r + 1 = t) (hr : r₀ ≤ r) (k : κ)

/-- Mathlib's homology data at the canonical indices. -/
private abbrev transition (X : SpectralObject C I) [X.HasSpectralSequence data] :
    (((X.spectralSequence data).page r hr).sc k).HomologyData :=
  X.spectralSequenceHomologyData data r t hrt hr _ k _ rfl rfl _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl (data.deg k - 1) (data.deg k) (data.deg k + 1) rfl

private theorem transition_iso (X : SpectralObject C I) [X.HasSpectralSequence data] :
    (X.spectralSequence data).iso r t k hrt hr =
      (transition data r t hrt hr k X).left.homologyIso ≪≫
        (canonical data X t (by omega) k).symm := by
  rw [X.spectralSequence_iso data r t hrt hr _ k _ rfl rfl _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl (data.deg k - 1) (data.deg k) (data.deg k + 1) rfl,
    HomologicalComplex.homologyIsoSc'_eq_refl, Iso.refl_trans]

/-- The kernel of the differential is represented by extending the leftmost
interval only. Its image on the next page extends the rightmost one too. -/
private theorem transition_map :
    HomologicalComplex.homologyMap (page φ data r hr) k ≫
        (transition data r t hrt hr k Y).left.homologyIso.hom =
      (transition data r t hrt hr k X).left.homologyIso.hom ≫
        term φ (homOfLE (data.le₀₁ t k (by omega))) (homOfLE (data.le₁₂ k))
          (homOfLE (data.le₂₃ t k (by omega)))
          (data.deg k - 1) (data.deg k) (data.deg k + 1) := by
  refine homology_iso_map ((HomologicalComplex.shortComplexFunctor C (c r) k).map
    (page φ data r hr)) (transition data r t hrt hr k X).left
      (transition data r t hrt hr k Y).left
      (term φ (homOfLE (data.le₀₁ t k (by omega))) (homOfLE (data.le₁₂ k))
        (homOfLE (data.le₂₃ r k hr)) (data.deg k - 1) (data.deg k) (data.deg k + 1)) _ ?_ ?_
  · simp only [transition, SpectralObject.spectralSequenceHomologyData_left_i,
      HomologicalComplex.shortComplexFunctor_map_τ₂, page_f, Category.assoc,
      SpectralObject.mapFourδ₁Toδ₀', term_map_assoc, iso_entry]
  · simp only [transition, SpectralObject.spectralSequenceHomologyData_left_π,
      SpectralObject.mapFourδ₄Toδ₃', term_map]

end

/-- Morphism of spectral sequences induced by a morphism of spectral objects. -/
@[simps]
def sequence : X.spectralSequence data ⟶ Y.spectralSequence data where
  hom r hr := page φ data r hr
  comm r t k hrt hr := by
    rw [transition_iso data r t hrt hr k X, transition_iso data r t hrt hr k Y,
      Iso.trans_hom, Iso.trans_hom, Category.assoc, page_f, Iso.symm_hom, Iso.symm_hom,
      ← Category.assoc, transition_map, Category.assoc]
    exact congrArg (_ ≫ ·) (iso_entry φ data t (by omega) k _ _ _ _ rfl rfl rfl rfl
      (data.deg k - 1) (data.deg k) (data.deg k + 1) rfl).symm

@[simp]
theorem sequence_id : sequence (𝟙 X) data = 𝟙 _ := by
  apply SpectralSequence.hom_ext
  intro r hr
  ext k : 1
  change entry (𝟙 X) data r hr k = 𝟙 _
  rw [entry, term_id .., Category.id_comp, Iso.hom_inv_id]

theorem sequence_comp [Z.HasSpectralSequence data] (ψ : Y ⟶ Z) :
    sequence (φ ≫ ψ) data = sequence φ data ≫ sequence ψ data := by
  apply SpectralSequence.hom_ext
  intro r hr
  ext k : 1
  change entry (φ ≫ ψ) data r hr k = entry φ data r hr k ≫ entry ψ data r hr k
  simp only [entry, term_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Compatibility with the canonical identification of the first page. -/
@[reassoc]
theorem firstPage [data.HasFirstPageComputation] (k : κ)
    (i j : I) (hi : i = data.i₁ k) (hj : j = data.i₂ k)
    (n : ℤ) (hn : n = data.deg k) :
    ((sequence φ data).hom r₀).f k ≫ (Y.spectralSequenceFirstPageXIso data k i j hi hj n hn).hom =
      (X.spectralSequenceFirstPageXIso data k i j hi hj n hn).hom ≫
        (φ.hom n).app (mk₁ (homOfLE (data.le₁₂' k hi hj))) := by
  rw [sequence_hom, page_f, SpectralObject.spectralSequenceFirstPageXIso,
    SpectralObject.spectralSequenceFirstPageXIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    entry_iso_assoc ..]
  exact congrArg (_ ≫ ·) (term_EIsoH φ (homOfLE (data.le₁₂' k hi hj)) (n - 1) n (n + 1))

end StackMHS.Weights.SpectralMap
