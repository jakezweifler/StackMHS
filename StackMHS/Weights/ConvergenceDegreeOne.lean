module

public import StackMHS.Weights.Abutment

/-!
# The bottom row in total degree one

The position (1,0) of a first-quadrant cohomological spectral sequence
stabilizes at E₂, without purity or degeneration assumptions elsewhere.
Its inclusion into the degree-one abutment is natural and realizes the
first filtration step.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace StackMHS.Weights

variable {C : Type*} [Category* C] [Abelian C]
  (E : CohomologicalSpectralSequenceNat C 1)

theorem d_from_one_zero (j : ℕ × ℕ) : (E.page 2).d (1, 0) j = 0 := by
  apply HomologicalComplex.shape
  intro h
  have : (0 : ℤ) + (1 - 2) = j.2 := h.2
  omega

theorem d_to_one_zero (j : ℕ × ℕ) : (E.page 2).d j (1, 0) = 0 := by
  apply HomologicalComplex.shape
  intro h
  have : (j.1 : ℤ) + 2 = 1 := h.1
  omega

/-- Isolated on E₂ for bidegree reasons alone. -/
def oneZeroStableIso : (E.page 2).X (1, 0) ≅ stableTerm E 1 0 :=
  ((E.page 2).iCyclesIso _ _ rfl (d_from_one_zero E _)).symm ≪≫
    (E.page 2).isoHomologyπ _ _ rfl (d_to_one_zero E _) ≪≫ E.iso 2 3 (1, 0)

variable {E} {E' : CohomologicalSpectralSequenceNat C 1}

@[reassoc]
theorem oneZeroStableIso_naturality (φ : E ⟶ E') :
    (φ.hom 2).f (1, 0) ≫ (oneZeroStableIso E').hom =
      (oneZeroStableIso E).hom ≫ (φ.hom 3).f (1, 0) := by
  have := (E.page 2).isIso_iCycles (1, 0) _ rfl (d_from_one_zero E _)
  rw [← cancel_epi ((E.page 2).iCycles (1, 0))]
  simp only [oneZeroStableIso, Iso.trans_hom, Iso.symm_hom, HomologicalComplex.isoHomologyπ_hom,
    ← HomologicalComplex.cyclesMap_i_assoc, HomologicalComplex.iCyclesIso_hom_inv_id_assoc,
    Category.assoc, ← HomologicalComplex.homologyπ_naturality_assoc]
  rw [φ.comm 2 3 _]

namespace Abutment

variable {H H' : C} (A : Abutment E 1 H) (B : Abutment E' 1 H')

/-- The bottom quotient has zero predecessor, so the projection is an isomorphism. -/
def firstStepIso : A.filtration.obj 1 ≅ stableTerm E 1 0 :=
  have : IsIso (A.π 0 (Nat.zero_le _)) :=
    (A.shortExact 0 (Nat.zero_le _)).isIso_g_iff.mpr A.bot
  asIso (A.π 0 (Nat.zero_le _))

/-- The degree-one cohomology of the E₁ bottom row realizes the first step. -/
def oneZeroIso : (E.page 1).homology (1, 0) ≅ A.filtration.obj 1 :=
  E.iso 1 2 (1, 0) ≪≫ oneZeroStableIso E ≪≫ A.firstStepIso.symm

@[reassoc]
theorem oneZeroIso_naturality (φ : A.Hom B) :
    HomologicalComplex.homologyMap (φ.pages.hom 1) (1, 0) ≫ B.oneZeroIso.hom =
      A.oneZeroIso.hom ≫ φ.abutment.natTrans.app 1 := by
  have h : φ.abutment.natTrans.app 1 ≫ B.firstStepIso.hom =
      A.firstStepIso.hom ≫ (φ.pages.hom 3).f (1, 0) :=
    φ.comm 0 (Nat.zero_le _)
  rw [← cancel_mono B.firstStepIso.hom]
  simp only [oneZeroIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, φ.pages.comm 1 2 (1, 0), Category.assoc, oneZeroStableIso_naturality]

/-- The degree-one edge inclusion, in the original abelian category. -/
abbrev oneZeroι : (E.page 1).homology (1, 0) ⟶ H :=
  A.oneZeroIso.hom ≫ A.filtration.ι.app 1

instance : Mono A.oneZeroι := by unfold oneZeroι; infer_instance

@[reassoc]
theorem oneZeroι_naturality (φ : A.Hom B) :
    HomologicalComplex.homologyMap (φ.pages.hom 1) (1, 0) ≫ B.oneZeroι =
      A.oneZeroι ≫ φ.abutment.hom := by
  unfold oneZeroι
  rw [← Category.assoc, oneZeroIso_naturality, Category.assoc, φ.abutment.comm,
    Category.assoc]

end Abutment

end StackMHS.Weights
