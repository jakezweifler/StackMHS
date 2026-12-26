module

public import StackMHS.Weights.ConvergenceCochain
public import StackMHS.Weights.SpectralObjectMapPages

/-!
# Naturality of convergence for finite spectral objects

A morphism of finite spectral objects induces maps of the spectral sequences
and of their abutments with their natural filtrations. The quotient maps
commute by identifying each term with the corresponding opcycles quotient
at page n+l+2 and transporting back along the stable diagonal.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.ComposableArrows

namespace StackMHS.Weights

variable {C : Type*} [Category* C] [Abelian C]

/-- Transport a map of filtered abutments along a commuting square. -/
def Abutment.Hom.transport {E F : CohomologicalSpectralSequenceNat C 1} {n : ℕ}
    {A B A' B' : C} {S : Abutment E n A} {T : Abutment F n B} (φ : S.Hom T)
    (e : A ≅ A') (f : B ≅ B') (g : A' ⟶ B') (w : φ.abutment.hom ≫ f.hom = e.hom ≫ g) :
    (S.transport e).Hom (T.transport f) where
  pages := φ.pages
  abutment :=
    { hom := g
      natTrans := φ.abutment.natTrans
      comm i := by
        change φ.abutment.natTrans.app i ≫ T.filtration.ι.app i ≫ f.hom =
          (S.filtration.ι.app i ≫ e.hom) ≫ g
        rw [← Category.assoc, φ.abutment.comm, Category.assoc, w, Category.assoc] }
  comm := φ.comm

namespace FiniteTower

section Stable

variable {E F : CohomologicalSpectralSequenceNat C 1} (φ : E ⟶ F)
  {n q : ℕ} (hq : q ≤ n) (r : ℤ) (hr : (n : ℤ) + 2 ≤ r)

@[reassoc]
theorem diagonalStepIso_naturality :
    (φ.hom r).f (diagonal n q) ≫ (diagonalStepIso F hq r hr).hom =
      (diagonalStepIso E hq r hr).hom ≫ (φ.hom (r + 1)).f (diagonal n q) := by
  have := (E.page r).isIso_iCycles (diagonal n q) _ rfl (d_from_diagonal E hq r hr _)
  rw [← cancel_epi ((E.page r).iCycles (diagonal n q))]
  simp only [diagonalStepIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.isoHomologyπ_hom,
    ← HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.iCyclesIso_hom_inv_id_assoc,
    Category.assoc, ← HomologicalComplex.homologyπ_naturality_assoc]
  rw [φ.comm r (r + 1) _]

@[reassoc]
theorem stableTermLaterIso_naturality :
    (φ.hom (n + 2)).f (diagonal n q) ≫ (stableTermLaterIso F hq r hr).hom =
      (stableTermLaterIso E hq r hr).hom ≫ (φ.hom r).f (diagonal n q) := by
  induction r, hr using Int.leInduction with
  | base => simp [stableTermLaterIso, Int.leInduction_base]
  | succ r hr ih =>
    unfold stableTermLaterIso at *
    rw [Int.leInduction_add_one _ _ r hr, Int.leInduction_add_one _ _ r hr,
      Iso.trans_hom, Iso.trans_hom, ← Category.assoc, ih, Category.assoc,
      diagonalStepIso_naturality, Category.assoc]

end Stable

variable {l : ℕ} {X Y : SpectralObject C (Fin (l + 1))} (φ : X ⟶ Y)

/-- The underlying map on total cohomology. -/
abbrev onTotal (n : ℕ) : total X n ⟶ total Y n :=
  (φ.hom n).app (mk₁ (lower ⊤))

/-- The map on the filtration step below row q. -/
abbrev onStep (n q : ℕ) : step X n q ⟶ step Y n q :=
  SpectralMap.opcycles φ (lower _) (upper _) n

@[reassoc]
theorem onStep_ι (n q : ℕ) :
    onStep φ n q ≫ stepι Y n q = stepι X n q ≫ onTotal φ n :=
  SpectralMap.opcycles_from φ _ _ _ _ rfl

theorem stepMap_onStep (n : ℕ) {q t : ℕ} (h : q ≤ t) :
    stepMap X n h ≫ onStep φ n t = onStep φ n q ≫ stepMap Y n h := by
  rw [← cancel_mono (stepι Y n t), Category.assoc, onStep_ι, stepMap_ι_assoc,
    Category.assoc, stepMap_ι, onStep_ι]

variable [NonnegativeRows X] [NonnegativeRows Y]

/-- The induced morphism preserves the filtration on total cohomology. -/
def filteredMap (n : ℕ) : (abutment X n).filtered ⟶ (abutment Y n).filtered where
  hom := onTotal φ n
  natTrans :=
    { app := onStep φ n
      naturality _ _ f := stepMap_onStep φ n (leOfHom f) }
  comm := onStep_ι φ n

/-- All pages, including the first one. -/
abbrev sequenceMap : sequence X ⟶ sequence Y :=
  SpectralMap.sequence φ (core l)

@[reassoc]
theorem firstPageIso_naturality (i : ℕ × ℕ) :
    ((sequenceMap φ).hom 1).f i ≫ (firstPageIso Y i).hom =
      (firstPageIso X i).hom ≫ (φ.hom ((i.1 : ℤ) + i.2)).app (mk₁ (columnArrow l i.1)) :=
  SpectralMap.firstPage φ (core l) i _ _ rfl rfl _ rfl

/-- Map on the explicit quotient term in the opcycles sequence. -/
abbrev onQuotient (n q : ℕ) : (stepSequence X n q).X₃ ⟶ (stepSequence Y n q).X₃ :=
  SpectralMap.term φ (lower _) (rowArrow l n (Nat.le_succ q)) (upper _)
    (n - 1) n (n + 1)

omit [NonnegativeRows X] [NonnegativeRows Y] in
@[reassoc]
theorem onStep_g (n q : ℕ) :
    onStep φ n (q + 1) ≫ (stepSequence Y n q).g = (stepSequence X n q).g ≫ onQuotient φ n q :=
  (SpectralMap.opcyclesToE_term φ (lower _) (rowArrow l n (Nat.le_succ q)) (upper _)
    (n - 1) n (n + 1) (lower _) rfl).symm

variable {n q : ℕ} (hq : q ≤ n)

@[reassoc]
theorem lateTermIso_naturality :
    ((sequenceMap φ).hom (n + l + 2)).f (diagonal n q) ≫ (lateTermIso Y hq).hom =
      (lateTermIso X hq).hom ≫ onQuotient φ n q := by
  unfold lateTermIso
  exact SpectralMap.entry_iso φ (core l) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

@[reassoc]
theorem quotientIso_naturality :
    onQuotient φ n q ≫ (quotientIso Y hq).hom =
      (quotientIso X hq).hom ≫ ((sequenceMap φ).hom (n + 2)).f (diagonal n q) := by
  rw [quotientIso, quotientIso, Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
    Iso.eq_inv_comp, Iso.trans_hom, Iso.trans_hom, Category.assoc, ← lateTermIso_naturality,
    stableTermLaterIso_naturality_assoc]

theorem projection_naturality :
    onStep φ n (q + 1) ≫ projection Y hq =
      projection X hq ≫ ((sequenceMap φ).hom (n + 2)).f (diagonal n q) := by
  refine (onStep_g_assoc φ n q (quotientIso Y hq).hom).trans ?_
  rw [quotientIso_naturality]
  exact (Category.assoc (stepSequence X n q).g (quotientIso X hq).hom _).symm

/-- A commuting map of spectral objects automatically respects the entire
convergence data and stable identifications. -/
def abutmentMap (n : ℕ) : (abutment X n).Hom (abutment Y n) where
  pages := sequenceMap φ
  abutment := filteredMap φ n
  comm _ hq := projection_naturality φ hq

end FiniteTower

end StackMHS.Weights
