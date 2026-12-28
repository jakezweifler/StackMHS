module

public import StackMHS.Weights.FirstPageTruncation

/-!
# Reading a spectral sequence with quasi-isomorphic rows

Start with a first-quadrant spectral sequence. Given isomorphisms in row
cohomology through a fixed total degree, substitute the new cochain rows
up to that degree by good truncation. The later pages and the abutment
filtration are unchanged. This permits comparison in every finite range
without any assertion at an unstable edge of a Čech truncation.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace StackMHS.Weights.FirstPage

variable {C : Type*} [Category* C] [Abelian C]

section Rows
variable (R : ℕ → CochainComplex C ℕ)

/-- The horizontal differential of a family of rows. -/
def diff (i j : ℕ × ℕ) : (R i.2).X i.1 ⟶ (R j.2).X j.1 :=
  if h : i.2 = j.2 then (R i.2).d i.1 j.1 ≫ eqToHom (by rw [h]) else 0

@[simp] theorem diff_same (p r q : ℕ) :
    diff R (p,q) (r,q) = (R q).d p r := by simp [diff]

def rows : HomologicalComplex C horizontal where
  X i := (R i.2).X i.1
  d := diff R
  shape := by
    rintro ⟨p,q⟩ ⟨r,s⟩ h
    by_cases e : q = s
    · subst s
      rw [diff_same]
      apply HomologicalComplex.shape
      intro t
      apply h
      change p + 1 = r at t
      exact ⟨show (p : ℤ) + 1 = r by omega, show (q : ℤ) + 0 = q by omega⟩
    · simp [diff, e]
  d_comp_d' := by
    rintro ⟨p,q⟩ ⟨r,s⟩ ⟨t,u⟩ h h'
    obtain rfl : q = s := by exact_mod_cast (show (q : ℤ) = s by simpa using h.2)
    obtain rfl : q = u := by exact_mod_cast (show (q : ℤ) = u by simpa using h'.2)
    simp

theorem rows_d (p r q : ℕ) : (rows R).d (p,q) (r,q) = (R q).d p r :=
  diff_same R p r q

def rowHomology (p q : ℕ) : (rows R).homology (p,q) ≅ (R q).homology p := by
  let e : (rows R).sc' (p-1,q) (p,q) (p+1,q) ≅ (R q).sc' (p-1) p (p+1) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.id_comp ((R q).d (p-1) p)).trans
        ((rows_d R (p-1) p q).symm.trans (Category.comp_id _).symm))
      ((Category.id_comp ((R q).d p (p+1))).trans
        ((rows_d R p (p+1) q).symm.trans (Category.comp_id _).symm))
  refine (rows R).homologyIsoSc' (p-1,q) (p,q) (p+1,q) ?_ ?_ ≪≫
    ShortComplex.homologyMapIso e ≪≫ ((R q).homologyIsoSc' (p-1) p (p+1) ?_ ?_).symm
  · cases p with
    | zero =>
      apply ComplexShape.prev_eq_self'
      intro i hi
      have : (i.1 : ℤ) + 1 = 0 := hi.1
      omega
    | succ p =>
      apply ComplexShape.prev_eq'
      exact ⟨by simp, by simp⟩
  · apply ComplexShape.next_eq'
    exact ⟨by simp, by simp⟩
  · cases p with
    | zero => exact (ComplexShape.up ℕ).prev_eq_self' _ (fun i => Nat.succ_ne_zero i)
    | succ p => exact (ComplexShape.up ℕ).prev_eq' (show p + 1 = p + 1 from rfl)
  · exact (ComplexShape.up ℕ).next_eq' (show p + 1 = p + 1 from rfl)

end Rows

variable (E : CohomologicalSpectralSequenceNat C 1) (R : ℕ → CochainComplex C ℕ) (l : ℕ)
  (e : ∀ p q, p + q ≤ l → ((R q).homology p ≅ (E.page 1 (le_refl 1)).homology (p,q)))

abbrev replacement := splice (rows R) (E.page 1 (le_refl 1)) l

def newPage (r : ℤ) (hr : 1 ≤ r) :
    HomologicalComplex C (ComplexShape.spectralSequenceNat (r, 1-r)) :=
  if h : r = 1 then by subst r; exact replacement E R l else E.page r hr

/-- At the cut take the cycles on the new side and the cokernel on
the original side. This comparison therefore includes both edge terms. -/
def compareHomology (i : ℕ × ℕ) : (replacement E R l).homology i ≅ (E.page 1 (le_refl 1)).homology i := by
  by_cases h : inside l i
  · exact lowerHomology (rows R) (E.page 1 (le_refl 1)) l i h ≪≫ rowHomology R i.1 i.2 ≪≫ e i.1 i.2 h
  · exact upperHomology (rows R) (E.page 1 (le_refl 1)) l i h

/-- An actual first-quadrant spectral sequence with the changed first page. -/
def sequence : CohomologicalSpectralSequenceNat C 1 where
  page := newPage E R l
  iso r r' i h hr := by
    subst r'
    by_cases a : r = 1
    · subst r
      exact compareHomology E R l e i ≪≫ E.iso 1 2 i
    · unfold newPage
      rw [dite_eq_right a, dite_eq_right (show r + 1 ≠ 1 by omega)]
      exact E.iso r (r+1) i

theorem page_after (r : ℤ) (hr : 2 ≤ r) :
    (sequence E R l e).page r = E.page r := by
  change newPage E R l r _ = _
  rw [newPage, dite_eq_right (show r ≠ 1 by omega)]

def termIso (p q : ℕ) (h : p + q < l) :
    ((sequence E R l e).page 1 (le_refl 1)).X (p,q) ≅ (R q).X p :=
  interior (rows R) (E.page 1 (le_refl 1)) l (p,q) h

theorem termIso_d (p q : ℕ) (h : p + 1 + q < l) :
    ((sequence E R l e).page 1 (le_refl 1)).d (p,q) (p+1,q) ≫
      (termIso E R l e (p+1) q h).hom =
    (termIso E R l e p q (by omega)).hom ≫ (R q).d p (p+1) := by
  have t := (projection (rows R) (E.page 1 (le_refl 1)) l).comm (p,q) (p+1,q)
  rw [rows_d] at t
  exact t.symm

/-- All stable terms agree because their page numbers are at least two. -/
def stableIso (n q : ℕ) :
    stableTerm E n q ≅ stableTerm (sequence E R l e) n q :=
  eqToIso (by unfold stableTerm; rw [page_after E R l e _ (by omega)])

/-- Retain the original filtration and identify its successive quotients
with the same stable terms on the new sequence. -/
def abutment {n : ℕ} {H : C} (A : Abutment E n H) :
    Abutment (sequence E R l e) n H where
  filtration := A.filtration
  bot := A.bot
  top := A.top
  π q hq := A.π q hq ≫ (stableIso E R l e n q).hom
  zero q hq := by rw [← Category.assoc, A.zero, zero_comp]
  shortExact q hq := by
    apply ShortComplex.shortExact_of_iso _ (A.shortExact q hq)
    exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (stableIso E R l e n q)
      ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _)

/-- Read row cohomology on page two, including the final retained cycles. -/
def secondIso (p q : ℕ) (h : p + q ≤ l) :
    ((sequence E R l e).page 2).X (p,q) ≅ (R q).homology p :=
  ((sequence E R l e).iso 1 2 (p,q)).symm ≪≫
  lowerHomology (rows R) (E.page 1 (le_refl 1)) l (p,q) h ≪≫ rowHomology R p q

end StackMHS.Weights.FirstPage
