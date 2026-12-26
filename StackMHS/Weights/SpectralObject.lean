module

public import StackMHS.Weights.Degeneration
public import Mathlib.Algebra.Homology.SpectralObject.FirstPage

/-!
# The E₁ spectral sequence of a finite decreasing filtration

We use mathlib's `Abelian.SpectralObject` (Verdier, *Des catégories dérivées
des catégories abéliennes*, II.4). Number its l successive quotients by
columns p = 0,…,l−1, in **decreasing** filtration order. Since the spectral
object uses increasing indices, put c(p) = clamp(l−p, 0, l). Then

* E₁(p,q) = H^(p+q)(c(p+1) → c(p)).
* d₁ is the connecting homomorphism of consecutive intervals.
* Eᵣ(p,q) uses c(p+r) ≤ c(p+1) ≤ c(p) ≤ c(p+1−r).

The only support condition is vanishing of the cohomology of each successive
quotient in total degrees below its column. We verify the first-quadrant
edge conditions required by mathlib's general spectral sequence construction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ComposableArrows

universe u

namespace StackMHS.Weights.FiniteTower

variable {C : Type*} [Category* C] [Abelian C]

section Indices

variable (l : ℕ)

/-- A decreasing column index, clamped to the finite indexing category. -/
def cut (p : ℤ) : Fin (l + 1) := Fin.clamp ((l : ℤ) - p).toNat l

theorem cut_antitone : Antitone (cut l) := by
  intro p q hpq
  exact Fin.clamp_monotone (by omega)

theorem cut_top {p : ℤ} (hp : p ≤ 0) : cut l p = ⊤ := by
  apply Fin.ext
  change min ((l : ℤ) - p).toNat l = l
  omega

theorem cut_bot {p : ℤ} (hp : (l : ℤ) ≤ p) : cut l p = ⊥ := by
  apply Fin.ext
  change min ((l : ℤ) - p).toNat l = 0
  omega

/-- The arrow representing the pth quotient. -/
abbrev columnArrow (p : ℤ) : cut l (p + 1) ⟶ cut l p :=
  homOfLE (cut_antitone l (by omega))

/-- Indexing recipe for the spectral sequence, starting on page one. -/
@[simps deg i₀ i₁ i₂ i₃, implicit_reducible]
def core : SpectralObject.SpectralSequenceDataCore (Fin (l + 1))
    (fun r => ComplexShape.spectralSequenceNat (r, 1 - r)) 1 where
  deg i := (i.1 : ℤ) + i.2
  i₀ r i _ := cut l (i.1 + r)
  i₁ i := cut l (i.1 + 1)
  i₂ i := cut l i.1
  i₃ r i _ := cut l (i.1 + 1 - r)
  le₀₁ r i hr := cut_antitone l (by omega)
  le₁₂ i := cut_antitone l (by omega)
  le₂₃ r i hr := cut_antitone l (by omega)
  hc r i j hij hr := by
    obtain ⟨h₁, h₂⟩ := hij
    omega
  hc₀₂ r i j hij hr := congrArg (cut l) hij.1
  hc₁₃ r i j hij hr := by
    have h : (i.1 : ℤ) + r = j.1 := hij.1
    exact congrArg (cut l) (by omega)
  antitone_i₀ r s i hr hrs := cut_antitone l (by omega)
  monotone_i₃ r s i hr hrs := cut_antitone l (by omega)
  i₀_prev r s i j hij hrs hr := by
    have h : (i.1 : ℤ) + r = j.1 := hij.1
    exact congrArg (cut l) (by omega)
  i₃_next r s i j hij hrs hr := by
    have h : (i.1 : ℤ) + r = j.1 := hij.1
    exact congrArg (cut l) (by omega)

instance : (core l).HasFirstPageComputation where
  hi₀₁ _ := rfl
  hi₂₃ i := by simp

end Indices

variable {l : ℕ} (X : SpectralObject C (Fin (l + 1)))

/-- Cohomology in total degree m of the pth successive quotient. -/
abbrev column (p m : ℤ) := (X.H m).obj (mk₁ (columnArrow l p))

/-- No negative rows in the first page. Only the l actual columns are tested. -/
class NonnegativeRows : Prop where
  vanish (p : ℤ) (hp : 0 ≤ p) (hpl : p < l) (m : ℤ) (hm : m < p) :
    IsZero (column X p m)

theorem isZero_column_of_ge {p : ℤ} (hp : (l : ℤ) ≤ p) (m : ℤ) :
    IsZero (column X p m) := by
  have he : cut l (p + 1) = cut l p := (cut_bot l (by omega)).trans (cut_bot l hp).symm
  have := isIso_homOfLE he
  exact X.isZero_H_map_mk₁_of_isIso m (columnArrow l p)

variable [NonnegativeRows X]

theorem isZero_column {p : ℤ} (hp : 0 ≤ p) {m : ℤ} (hm : m < p) :
    IsZero (column X p m) := by
  rcases lt_or_ge p (l : ℤ) with hpl | hpl
  · exact NonnegativeRows.vanish p hp hpl m hm
  · exact isZero_column_of_ge X hpl m

instance : X.HasSpectralSequence (core l) where
  isZero_H_obj_mk₁_i₀_le r s i he m hm hrs hr := by
    subst s
    have hq : (i.2 : ℤ) + 1 - r < 0 := by
      by_contra! h
      apply he ((i.1 + r).toNat, (i.2 + 1 - r).toNat)
      rw [ComplexShape.spectralSequenceNat_rel_iff]
      dsimp
      omega
    rw [core_deg] at hm
    have heq : (core l).i₀ (r + 1) i = cut l ((i.1 : ℤ) + r + 1) := by
      rw [core_i₀, add_assoc]
    have aux (a b : Fin (l + 1)) (ha : a = cut l ((i.1 : ℤ) + r + 1))
        (hb : b = cut l ((i.1 : ℤ) + r)) (hab : a ≤ b) :
        IsZero ((X.H m).obj (mk₁ (homOfLE hab))) := by
      subst a b
      exact isZero_column X (p := (i.1 : ℤ) + r) (by omega) (by omega)
    exact aux _ _ heq rfl ((core l).i₀_le r (r + 1) i)
  isZero_H_obj_mk₁_i₃_le r s i he m hm hrs hr := by
    have hp : (i.1 : ℤ) < r := by
      by_contra! h
      apply he ((i.1 - r).toNat, (i.2 - 1 + r).toNat)
      rw [ComplexShape.spectralSequenceNat_rel_iff]
      dsimp
      omega
    have heq : (core l).i₃ r i = (core l).i₃ s i := by
      rw [core_i₃, core_i₃, cut_top l (by omega), cut_top l (by omega)]
    have := isIso_homOfLE heq
    apply X.isZero_H_map_mk₁_of_isIso

/-- The first quadrant cohomological spectral sequence, starting on E₁. -/
abbrev sequence : CohomologicalSpectralSequenceNat C 1 :=
  X.spectralSequence (core l)

/-- E₁ is the cohomology of the successive quotients. -/
def firstPageIso (i : ℕ × ℕ) :
    ((sequence X).page 1).X i ≅ column X i.1 ((i.1 : ℤ) + i.2) :=
  X.spectralSequenceFirstPageXIso (core l) i _ _ rfl rfl _ rfl

/-- The horizontal differential on E₁ is the actual connecting morphism. -/
theorem firstPage_d (p q : ℕ) :
    ((sequence X).page 1).d (p, q) (p + 1, q) =
      (firstPageIso X (p, q)).hom ≫
      X.δ (columnArrow l (p + 1)) (columnArrow l p) (p + q) (p + 1 + q) ≫
      (firstPageIso X (p + 1, q)).inv :=
  X.spectralSequence_first_page_d_eq (core l) (p, q) (p + 1, q)
    (by simp) _ _ _ rfl rfl rfl (p + q) (p + 1 + q) rfl (by omega)

/-- Purity of the individual cohomology groups of the successive quotients
supplies exactly the first-page hypothesis of the degeneration theorem. -/
theorem pureRows (Y : SpectralObject MHSCat.{u} (Fin (l + 1))) [NonnegativeRows Y]
    (h : ∀ p q : ℕ, p < l → (column Y p ((p : ℤ) + q)).str.IsPure q) :
    ∀ i, (((sequence Y).page 1).X i).str.IsPure i.2 := by
  rintro ⟨p, q⟩
  apply MHSCat.isPure_of_iso (firstPageIso Y (p, q)).symm
  by_cases hp : p < l
  · exact h p q hp
  · exact MHSCat.isPure_of_isZero (isZero_column_of_ge Y (by omega) _) _

end StackMHS.Weights.FiniteTower
