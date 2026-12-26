module

public import StackMHS.Weights.Abutment
public import StackMHS.Weights.SpectralObject

/-!
# Convergence for a finite spectral object

For a spectral object indexed by `Fin (l+1)`, the increasing filtration on
the total cohomology in degree n has step q given by

    im[Hⁿ(⊥ → c(n+1−q)) ⟶ Hⁿ(⊥ → ⊤)].

We realize this image as mathlib's `opcycles`. The spectral object exact
sequences give the quotient between two adjacent steps. At a sufficiently
late page both outer cuts are endpoints, identifying the quotient with the
stable spectral sequence term on row q. This proves convergence in the
sense of `Abutment` under first-quadrant vanishing alone.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ComposableArrows

universe u

namespace StackMHS.Weights.FiniteTower

variable {C : Type*} [Category* C] [Abelian C] {l : ℕ}
  (X : SpectralObject C (Fin (l + 1)))

/-- Arrow from the bottom to a cutoff. -/
abbrev lower (i : Fin (l + 1)) : ⊥ ⟶ i := homOfLE bot_le

/-- Arrow from a cutoff to the top. -/
abbrev upper (i : Fin (l + 1)) : i ⟶ ⊤ := homOfLE le_top

/-- The cohomology of the full interval in degree n. -/
abbrev total (n : ℕ) := (X.H n).obj (mk₁ (lower (⊤ : Fin (l + 1))))

/-- The filtration step q in degree n includes the rows strictly below q. -/
abbrev rowCut (l n q : ℕ) : Fin (l + 1) := cut l ((n : ℤ) + 1 - q)

theorem rowCut_mono (l n : ℕ) : Monotone (rowCut l n) :=
  fun _ _ h => cut_antitone l (by omega)

abbrev rowArrow (l n : ℕ) {q t : ℕ} (h : q ≤ t) :
    rowCut l n q ⟶ rowCut l n t := homOfLE (rowCut_mono l n h)

section Filtration

variable (n : ℕ)

/-- The intrinsic subquotient realizing the qth filtration subobject. -/
abbrev step (q : ℕ) :=
  X.opcycles (lower (rowCut l n q)) (upper (rowCut l n q)) n

/-- The inclusion of a filtration step into total cohomology. -/
abbrev stepι (q : ℕ) : step X n q ⟶ total X n :=
  X.fromOpcycles _ _ _ rfl n

/-- The arrow induced by an increase of the cutoff. -/
abbrev stepMap {q t : ℕ} (h : q ≤ t) : step X n q ⟶ step X n t :=
  X.opcyclesMap _ _ _ _ (threeδ₂Toδ₁ (lower _) (rowArrow l n h) (upper _)
    (lower _) (upper _) rfl rfl) n

@[reassoc]
theorem stepMap_ι {q t : ℕ} (h : q ≤ t) : stepMap X n h ≫ stepι X n t = stepι X n q := by
  unfold stepMap stepι
  rw [X.opcyclesMap_fromOpcycles _ _ _ _ _ (by rfl) _ rfl _ (𝟙 _) _ rfl rfl,
    (X.H n).map_id, Category.comp_id]
  rfl

/-- The actual filtration by subobjects in the target abelian category. -/
def filtration : Filtration (total X n) ℕ where
  toMonoOver :=
    { obj q := MonoOver.mk (stepι X n q)
      map f := MonoOver.homMk (stepMap X n (leOfHom f)) (stepMap_ι X n _)
      map_id _ := Subsingleton.elim _ _
      map_comp _ _ := Subsingleton.elim _ _ }

/-- The filtration is exhaustive at step n + 1. -/
theorem top_step : IsIso ((filtration X n).ι.app (n + 1)) := by
  change IsIso (stepι X n (n + 1))
  apply X.isIso_fromOpcycles
  have ht : rowCut l n (n + 1) = ⊤ := cut_top l (by omega)
  have := isIso_homOfLE ht
  exact X.isZero_H_map_mk₁_of_isIso _ _

/-- Exact sequence for a change of cutoff, before identifying its quotient
with the corresponding term of the spectral sequence. -/
abbrev stepSequence (q : ℕ) :=
  X.shortComplexOpcyclesThreeδ₂Toδ₁ (lower _) (rowArrow l n (Nat.le_succ q)) (upper _)
    (lower _) (upper _) rfl rfl (n - 1) n (n + 1)

theorem stepSequence_shortExact (q : ℕ) : (stepSequence X n q).ShortExact :=
  X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact ..

end Filtration

section Bounded

variable [NonnegativeRows X]

/-- Successive quotient vanishing in degrees below the column implies
vanishing for the entire interval of columns starting at p. -/
theorem isZero_tail (p : ℕ) (m : ℤ) (hm : m < p) :
    IsZero ((X.H m).obj (mk₁ (lower (cut l p)))) := by
  have hbot (j : ℕ) (hj : l ≤ j) :
      IsZero ((X.H m).obj (mk₁ (lower (cut l j)))) := by
    have he : (⊥ : Fin (l + 1)) = cut l j := (cut_bot l (by omega)).symm
    have := isIso_homOfLE he
    exact X.isZero_H_map_mk₁_of_isIso _ _
  rcases le_total p l with hp | hp
  · induction hp using Nat.decreasingInduction with
    | self => exact hbot l le_rfl
    | of_succ j hj ih =>
      exact (X.exact₂ (lower _) (columnArrow l j) (lower _) rfl m).isZero_of_both_isZero
        (ih (by omega)) (isZero_column X (by omega) hm)
  · exact hbot p hp

/-- Before row zero, the filtration vanishes. -/
theorem bot_step (n : ℕ) : IsZero ((filtration X n).obj 0) := by
  change IsZero (step X n 0)
  apply X.isZero_opcycles
  have he : rowCut l n 0 = cut l (n + 1 : ℕ) := by simp [rowCut]
  rw [he]
  exact isZero_tail X (n + 1) n (by omega)

/-- The stable term on a first quadrant diagonal identifies with the same
position on every later page, without any purity hypothesis. -/
def stableTermLaterIso (E : CohomologicalSpectralSequenceNat C 1)
    {n q : ℕ} (hq : q ≤ n) (r : ℤ) (hr : (n : ℤ) + 2 ≤ r) :
    stableTerm E n q ≅ (E.page r).X (diagonal n q) :=
  Int.leInduction (motive := fun s hs =>
      stableTerm E n q ≅ (E.page s (by omega)).X (diagonal n q))
    (Iso.refl _) (fun s hs e => e ≪≫ diagonalStepIso E hq s hs) r hr

/-- On page n+l+2 the two outer cuts are the bottom and top, respectively.
Mathlib then identifies the term with the quotient in the opcycles sequence. -/
def lateTermIso {n q : ℕ} (hq : q ≤ n) :
    ((sequence X).page (n + l + 2)).X (diagonal n q) ≅ (stepSequence X n q).X₃ :=
  X.spectralSequencePageXIso (core l) (n + l + 2) (by omega) (diagonal n q)
    ⊥ (rowCut l n q) (rowCut l n (q + 1)) ⊤
    (by rw [core_i₀]; exact (cut_bot l (by omega)).symm)
    (by rw [core_i₁]; apply congrArg (cut l); dsimp [diagonal]; omega)
    (by rw [core_i₂]; apply congrArg (cut l); dsimp [diagonal]; omega)
    (by rw [core_i₃]; exact (cut_top l (by dsimp [diagonal]; omega)).symm)
    (n - 1) n (n + 1) (by rw [core_deg]; dsimp [diagonal]; omega)

/-- Identify the filtration quotient with the stable term on page n + 2. -/
def quotientIso {n q : ℕ} (hq : q ≤ n) :
    (stepSequence X n q).X₃ ≅ stableTerm (sequence X) n q :=
  (stableTermLaterIso (sequence X) hq (n + l + 2) (by omega) ≪≫ lateTermIso X hq).symm

/-- The map from the filtration step to its stable quotient on row q. -/
def projection {n q : ℕ} (hq : q ≤ n) :
    (filtration X n).obj (q + 1) ⟶ stableTerm (sequence X) n q :=
  (stepSequence X n q).g ≫ (quotientIso X hq).hom

theorem step_projection {n q : ℕ} (hq : q ≤ n) :
    filtrationStep (filtration X n) q ≫ projection X hq = 0 :=
  ((stepSequence X n q).zero_assoc (quotientIso X hq).hom).trans zero_comp

theorem step_projection_shortExact {n q : ℕ} (hq : q ≤ n) :
    (ShortComplex.mk _ _ (step_projection X hq)).ShortExact := by
  apply ShortComplex.shortExact_of_iso _ (stepSequence_shortExact X n q)
  exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (quotientIso X hq)
    ((Category.id_comp (stepSequence X n q).f).trans (Category.comp_id _).symm)
    (Category.id_comp ((stepSequence X n q).g ≫ (quotientIso X hq).hom))

/-- Convergence of the cohomological spectral sequence of a finite tower.
The only added hypothesis on the spectral object is `NonnegativeRows`. -/
def abutment (n : ℕ) : Abutment (sequence X) n (total X n) where
  filtration := filtration X n
  bot := bot_step X n
  top := top_step X n
  π _ hq := projection X hq
  zero _ hq := step_projection X hq
  shortExact _ hq := step_projection_shortExact X hq

end Bounded

section MixedHodge

variable (Y : SpectralObject MHSCat.{u} (Fin (l + 1))) [NonnegativeRows Y]
  (h : ∀ p q : ℕ, p < l → (column Y p ((p : ℤ) + q)).str.IsPure q)

include h in
/-- Purity of the quotient cohomology in its row implies E₂ degeneration. -/
theorem degenerates : DegeneratesAt (sequence Y) 2 :=
  firstQuadrant_degeneration _ (pureRows Y h)

/-- Weight zero on the total cohomology, computed from the first page. -/
def weightZeroIso (n : ℕ) :
    ((sequence Y).page 1).homology (n, 0) ≅ (MHSCat.weight 0).obj (total Y n) :=
  (abutment Y n).weightZeroIso (pureRows Y h)

/-- Each intrinsic weight graded piece is the indicated E₁ cohomology. -/
def grWeightIso (n q : ℕ) (hq : q ≤ n) :
    ((sequence Y).page 1).homology (diagonal n q) ≅ (MHSCat.grWeight q).obj (total Y n) :=
  (abutment Y n).grWeightIso (pureRows Y h) q hq

end MixedHodge

end StackMHS.Weights.FiniteTower
