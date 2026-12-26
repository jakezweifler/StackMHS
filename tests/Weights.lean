import StackMHS.Weights.Degeneration
import StackMHS.Hodge.Tate
import Mathlib.Algebra.Homology.Double

/-! Re-run with `lake env lean tests/Weights.lean`. -/

open CategoryTheory CategoryTheory.Limits
open StackMHS StackMHS.MHSCat StackMHS.Weights

#check @mapHomologyNatIso
#check @quasiIso_iff_forget
#check @quasiIso_iff_grWeight
#check @isPure_homology
#check @isPure_shortExact_iff
#check @degeneratesAt_of_pure
#check @firstQuadrant_degeneration
#check @firstQuadrant_homologyIso
#print axioms mapHomologyNatIso
#print axioms mapHomologyIso_naturality_functor
#print axioms grWeight_jointlyFaithful
#print axioms shortExact_iff_grWeight
#print axioms quasiIso_iff_forget
#print axioms quasiIso_iff_grWeight
#print axioms isPure_homology
#print axioms isPure_shortExact_iff
#print axioms pureGrWeightIso
#print axioms firstQuadrant_degeneration
#print axioms integral_degeneration
#print axioms finiteRows_degeneration
#print axioms firstQuadrant_homologyIso_naturality

universe u

noncomputable section

example (K : CochainComplex MHSCat.{u} ℤ) (n i : ℤ) :
    (((grWeight n).mapHomologicalComplex _).obj K).homology i ≅ (grWeight n).obj (K.homology i) :=
  mapHomologyIso (grWeight n) K i

example {K L : CochainComplex MHSCat.{u} ℤ} (φ : K ⟶ L) [QuasiIso φ] (p : ℤ) :
    QuasiIso (((hodge p).mapHomologicalComplex _).map φ) := inferInstance

namespace TwoTerms

open HomologicalComplex

abbrev shape (r : ℤ) := ComplexShape.spectralSequenceNat (r, 1 - r)
abbrev left : ℕ × ℕ := (0, 0)
abbrev right : ℕ × ℕ := (1, 0)

theorem adjacent : (shape 1).Rel left right := by simp [shape, left, right]

def f : of (MHS.tate 0) ⟶ of (MHS.tateSpace (ℚ × ℚ) 0) :=
  ofHom (MHS.tateMap 0 (LinearMap.inl ℚ ℚ ℚ))

/-- A first page with one nonzero differential, the inclusion of the first summand. -/
def initial : HomologicalComplex MHSCat.{0} (shape 1) := double f adjacent

theorem initial_pure (i : ℕ × ℕ) : (initial.X i).str.IsPure i.2 := by
  by_cases hl : i = left
  · subst i
    exact isPure_of_iso (doubleXIso₀ f adjacent).symm (MHS.isPure_tate 0)
  by_cases hr : i = right
  · subst i
    exact isPure_of_iso (doubleXIso₁ f adjacent (by decide)).symm
      (MHS.isPure_tateSpace (ℚ × ℚ) 0)
  exact isPure_of_isZero (isZero_double_X f adjacent i hl hr) _

example : initial.d left right ≠ 0 := by
  intro h
  have hf : f = 0 := by
    rw [← cancel_epi (doubleXIso₀ f adjacent).hom,
      ← cancel_mono (doubleXIso₁ f adjacent (by decide)).inv, Category.assoc,
      ← double_d, comp_zero, zero_comp]
    exact h
  have he := congrArg (fun g => (hom g).toLinearMap (1 : ℚ)) hf
  exact one_ne_zero (congrArg Prod.fst he : (1 : ℚ) = 0)

/-- The higher pages are the homology of the two-term complex with zero differentials. -/
def later (r : ℤ) : HomologicalComplex MHSCat.{0} (shape r) where
  X i := initial.homology i
  d _ _ := 0
  shape _ _ _ := rfl

def pages (r : ℤ) : HomologicalComplex MHSCat.{0} (shape r) :=
  if h : r = 1 then h.symm ▸ initial else later r

def exampleSequence : CohomologicalSpectralSequenceNat MHSCat.{0} 1 where
  page r _ := pages r
  iso r s i hrs hr := by
    subst s
    by_cases he : r = 1
    · subst r
      exact Iso.refl _
    · change (pages r).homology i ≅ (pages (r + 1)).X i
      rw [pages, dite_eq_right he, pages, dite_eq_right (show r + 1 ≠ 1 by omega)]
      exact ((later r).isoHomologyπ _ i rfl rfl).symm ≪≫ (later r).iCyclesIso i _ rfl rfl

example : DegeneratesAt exampleSequence 2 :=
  firstQuadrant_degeneration _ initial_pure

example : initial.homology right ≅ (exampleSequence.page 7).X right :=
  firstQuadrant_homologyIso exampleSequence initial_pure _ _

end TwoTerms
