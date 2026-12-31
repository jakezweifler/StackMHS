module

public import StackMHS.Hodge.Classical
public import StackMHS.Hodge.WeightRanks

/-!
# Weights on classical singular cohomology in degree one

For any complex scheme of finite type in SchFT, the singular comparison
preserves the weight steps and graded pieces. The top grade has type (1,1).
No smoothness or properness assumption is needed here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Betti.First

open StackMHS.MHS (weight_rank_iso)

local notation "s" => RingHom.id ℂ

/-- Complex points with their analytic topology. -/
abbrev points (X : SchFT ℂ) := X.pt (Sp.pt s)

/-- The mixed Hodge structure on classical rational singular H¹. -/
abbrev H1 (X : SchFT ℂ) : MHS (HsingQ (TopCat.of (points X)) 1) :=
  classicalMHS s 1 X

/-- Multiplicity of weight k in H¹. -/
abbrev multiplicity (X : SchFT ℂ) (k : ℤ) :=
  finrank ℚ (Filtered.Graded (H1 X).W k)

/-- Comparison on the actual classical singular groups. -/
def gradedComparison (Y : SchFT ℂ) (k : ℤ) :
    Filtered.Graded (H1 Y).W k ≃ₗ[ℚ] Filtered.Graded (schemeMHS s 1 Y).W k :=
  (MHSCat.forget.mapIso ((MHSCat.grWeight k).mapIso (classicalIso s 1 Y))).toLinearEquiv

/-- The geometric comparison to the library's augmented boundary chains. -/
theorem classical_rank (X : SchFT ℂ) (k : ℤ) :
    finrank ℚ ((H1 X).W k) = finrank ℚ ((schemeMHS s 1 X).W k) :=
  weight_rank_iso (classicalIso s 1 X) k

theorem classical_total (X : SchFT ℂ) :
    finrank ℚ (HsingQ (TopCat.of (points X)) 1) = finrank ℚ ((H1 X).W 2) := by
  rw [classical_rank, show (schemeMHS s 1 X).W 2 = ⊤ from (scheme_weights s 1 X).2,
    finrank_top]
  exact (Singular.cohomEquiv (TopCat.of (points X)) 1).finrank_eq

theorem classical_negative (X : SchFT ℂ) :
    finrank ℚ ((H1 X).W (-1)) = 0 := by
  rw [classical_rank, (scheme_weights s 1 X).1, finrank_bot]

/-- Weight zero in H¹ is the bottom grade. -/
theorem multiplicity_zero (X : SchFT ℂ) : multiplicity X 0 = finrank ℚ ((H1 X).W 0) := by
  have e := MHS.graded_rank (H1 X) 0
  rwa [show (0 : ℤ) - 1 = -1 by rfl, classical_negative, add_zero] at e

/-- Recover the first Betti number from the three grades, without choosing a splitting. -/
theorem finrank_eq_sum (X : SchFT ℂ) :
    finrank ℚ (HsingQ (TopCat.of (points X)) 1) =
      multiplicity X 0 + multiplicity X 1 + multiplicity X 2 := by
  rw [classical_total, multiplicity_zero]
  have a := MHS.graded_rank (H1 X) 1
  have b := MHS.graded_rank (H1 X) 2
  rw [show (1 : ℤ) - 1 = 0 by rfl] at a
  rw [show (2 : ℤ) - 1 = 1 by rfl] at b
  unfold multiplicity
  omega

theorem weight_two_top (X : SchFT ℂ) : (H1 X).W 2 = ⊤ := by
  rw [H1, classicalMHS, MHS.transport_W, show (schemeMHS s (↑(1 : ℕ)) X).W 2 = ⊤ from
    (scheme_weights s 1 _).2, Submodule.map_top, LinearMap.range_eq_top.mpr
    (Singular.cohomEquiv _ _).symm.surjective]

/-- A rational identification of the top grade of H¹ automatically has type (1,1).
The geometric bound F² = 0 is inherited by subquotients. -/
def topTateIso (X : SchFT ℂ) {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (e : Filtered.Graded (H1 X).W 2 ≃ₗ[ℚ] V) :
    MHSCat.of ((H1 X).grWeight 2) ≅ MHSCat.of (MHS.tateSpace V (-1)) := by
  let f : MHS.Hom ((H1 X).grWeight 2) (MHS.tateSpace V (-1)) :=
    { toLinearMap := e.toLinearMap
      mapW := by
        intro k
        by_cases h : k < 2
        · rw [((H1 X).isPure_grWeight 2).below k h, Submodule.map_bot]
          exact bot_le
        · rw [(MHS.isPure_tateSpace V (-1)).above k (by omega)]
          exact le_top
      mapF := by
        intro p
        by_cases h : p ≤ 1
        · simp [MHS.tateSpace, h]
        · have hf : (H1 X).F p = ⊥ := by
            rw [H1, classicalMHS, MHS.transport_F, schemeMHS, singularMHS, MHS.transport_F,
              cellMHS_F_bot _ _ _ _ (fun _ => by change (1 : ℤ) - 0 < p; omega),
              Submodule.map_bot, Submodule.map_bot]
          have hinj : Function.Injective (((H1 X).W 2).subtype.baseChange ℂ) :=
            (Module.FaithfullyFlat.lTensor_injective_iff_injective ℚ ℂ _).mpr
              ((H1 X).W 2).subtype_injective
          have hgr : ((H1 X).grWeight 2).F p = ⊥ := by
            change (((H1 X).F p).comap (((H1 X).W 2).subtype.baseChange ℂ)).map
              ((Filtered.previous (H1 X).W 2).mkQ.baseChange ℂ) = ⊥
            rw [hf, Submodule.comap_bot, LinearMap.ker_eq_bot.mpr hinj, Submodule.map_bot]
          rw [hgr, Submodule.map_bot]
          exact bot_le }
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom f) e.bijective
  exact asIso (MHSCat.ofHom f)

end StackMHS.Betti.First
