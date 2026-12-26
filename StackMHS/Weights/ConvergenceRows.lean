module

public import StackMHS.Weights.ConvergenceBottom

/-!
# Row support for first-quadrant spectral sequences

If E₁ is supported in rows a through b, then no differential on any page
r ≥ b − a + 2 can meet two nonzero terms. When applying an exact functor
leaves just one row, its first differential computes the image of the
abutment, naturally in maps of convergent spectral sequences.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace StackMHS.Weights

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  {E E' : CohomologicalSpectralSequenceNat C 1}

/-- Vertical support on the first page, allowing the interval to be empty. -/
def RowsBetween (E : CohomologicalSpectralSequenceNat C 1) (a b : ℤ) : Prop :=
  ∀ p q : ℕ, (q : ℤ) < a ∨ b < q → IsZero ((E.page 1).X (p, q))

namespace RowsBetween

variable {a b : ℤ} (h : RowsBetween E a b)

include h in
theorem vanishes (i : ℕ × ℕ) (hi : (i.2 : ℤ) < a ∨ b < i.2)
    (r : ℤ) (hr : 1 ≤ r := by omega) :
    IsZero ((E.page r hr).X i) :=
  isZero_page E i (h i.1 i.2 hi) r hr

include h in
/-- A bound on the width of the strip bounds the page of degeneration. -/
theorem degenerates (s : ℤ) (hs : 1 ≤ s := by omega) (hw : b - a + 2 ≤ s := by omega) :
    DegeneratesAt E s hs := by
  intro r hr i j
  by_cases hij : (ComplexShape.spectralSequenceNat (r, 1 - r)).Rel i j
  · have hq : (i.2 : ℤ) + (1 - r) = j.2 := hij.2
    by_cases hi : b < (i.2 : ℤ)
    · exact (h.vanishes i (.inr hi) r).eq_of_src _ _
    · exact (h.vanishes j (.inl (by omega)) r).eq_of_tgt _ _
  · exact (E.page r).shape i j hij

end RowsBetween

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {n k : ℕ}

/-- After the exact functor F only row k can be nonzero. -/
abbrev SingleRow (E : CohomologicalSpectralSequenceNat C 1) (k : ℕ) : Prop :=
  RowsBetween (mapPages F E) k k

theorem singleRow_stableTerm_isZero (h : SingleRow F E k) (n j : ℕ)
    (_hj : j ≤ n) (hne : j ≠ k) : IsZero (F.obj (stableTerm E n j)) :=
  h.vanishes (diagonal n j) (by dsimp [diagonal]; omega) (n + 2)

/-- Stabilization of the only possibly nonzero row after F. -/
def stableRowIso (h : SingleRow F E k) (n : ℕ) :
    F.obj ((E.page 2).X (diagonal n k)) ≅ F.obj (stableTerm E n k) :=
  (h.degenerates 2).stableIso (n + 2) (diagonal n k)

namespace Abutment

variable {H H' : C} (A : Abutment E n H) (B : Abutment E' n H')
  (hk : k ≤ n) (h : SingleRow F E k)

/-- The cohomology of the surviving row, after applying F, gives F of
the abutment in the corresponding total degree. -/
def singleRowIso : F.obj ((E.page 1).homology (diagonal n k)) ≅ F.obj H :=
  F.mapIso (E.iso 1 2 (diagonal n k)) ≪≫ stableRowIso F h n ≪≫
    A.extractIso F hk (singleRow_stableTerm_isZero F h n)

@[reassoc]
theorem singleRowIso_naturality (φ : A.Hom B) (h' : SingleRow F E' k) :
    F.map (HomologicalComplex.homologyMap (φ.pages.hom 1) (diagonal n k)) ≫
        (B.singleRowIso F hk h').hom =
      (A.singleRowIso F hk h).hom ≫ F.map φ.abutment.hom := by
  have hs : F.map ((φ.pages.hom 2).f (diagonal n k)) ≫
      (stableRowIso F h' n).hom = (stableRowIso F h n).hom ≫
        F.map ((φ.pages.hom (n + 2)).f (diagonal n k)) :=
    DegeneratesAt.stableIso_naturality (h.degenerates 2) (h'.degenerates 2)
      ((mapSpectralSequence F _ _).map φ.pages) (n + 2) (diagonal n k)
  simp only [singleRowIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← F.map_comp_assoc, φ.pages.comm 1 2 (diagonal n k), F.map_comp, Category.assoc,
    ← Category.assoc (F.map ((φ.pages.hom 2).f (diagonal n k))), hs, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (A.extractIso_naturality B F hk
    (singleRow_stableTerm_isZero F h n) φ (singleRow_stableTerm_isZero F h' n)))

end Abutment

end StackMHS.Weights
