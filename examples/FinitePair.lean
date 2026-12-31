module

public import StackMHS.Hodge.Classical
public import StackMHS.Boundary.PairComponents
public import StackMHS.Betti.Singular.Path

/-!
# A finite set of points in a complex scheme

These lemmas are shared by the puncture and normalization calculations. The
ambient scheme need not be smooth. All weight filtrations come from StackMHS.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Boundary
open scoped StackMHS.Betti

namespace StackMHS.Examples

local notation "s" => RingHom.id ℂ

/-- Complex points with their analytic topology. -/
abbrev points (X : SchFT ℂ) := X.pt (Sp.pt s)

/-- The mixed Hodge structure on classical rational singular H¹. -/
abbrev H1 (X : SchFT ℂ) : MHS (HsingQ (TopCat.of (points X)) 1) :=
  classicalMHS s 1 X

/-- Multiplicity of weight k in H¹. -/
abbrev multiplicity (X : SchFT ℂ) (k : ℤ) :=
  finrank ℚ (Filtered.Graded (H1 X).W k)

theorem graded_rank {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (M : MHS V) (k : ℤ) :
    finrank ℚ (Filtered.Graded M.W k) + finrank ℚ (M.W (k - 1)) = finrank ℚ (M.W k) := by
  have e := Submodule.submoduleOfEquivOfLe
    (M.monoW (show k - 1 ≤ k by omega))
  exact e.finrank_eq ▸ (Filtered.previous M.W k).finrank_quotient_add_finrank

theorem weight_rank_iso {A B : MHSCat.{0}} (e : A ≅ B) (k : ℤ) :
    finrank ℚ (A.str.W k) = finrank ℚ (B.str.W k) :=
  (MHSCat.forget.mapIso ((MHSCat.weight k).mapIso e)).toLinearEquiv.finrank_eq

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

/-- Every component of a finite Hausdorff space is a point. -/
theorem component_card (T : Type) [TopologicalSpace T] [DiscreteTopology T] :
    Nat.card (ZerothHomotopy T) = Nat.card T := by
  apply Nat.card_congr
  refine (Equiv.ofBijective ZerothHomotopy.mk ⟨?_, ZerothHomotopy.mk_surjective⟩).symm
  intro x y h
  obtain ⟨p⟩ : Joined x y := Quotient.exact h
  exact p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace 0 1).trans p.target)

/-- All loops in a discrete space are constant, so its first cohomology vanishes. -/
theorem discrete_h1 (T : Type) [TopologicalSpace T] [DiscreteTopology T] :
    Subsingleton (cohom ℚ T 1) := by
  constructor
  intro a b
  apply loopValue_ext
  intro x p
  have h : p = Path.refl x := by
    apply Path.ext
    funext t
    exact (p.continuous.isConst_of_preconnectedSpace t 0).trans p.source
  rw [h, loopValue_refl, loopValue_refl]

private theorem rank_exact {A B C D : Type}
    [AddCommGroup A] [Module ℚ A] [FiniteDimensional ℚ A]
    [AddCommGroup B] [Module ℚ B] [FiniteDimensional ℚ B]
    [AddCommGroup C] [Module ℚ C] [FiniteDimensional ℚ C]
    [AddCommGroup D] [Module ℚ D] [FiniteDimensional ℚ D]
    (f : A →ₗ[ℚ] B) (g : B →ₗ[ℚ] C) (h : C →ₗ[ℚ] D)
    (hfg : Function.Exact f g) (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    finrank ℚ C = finrank ℚ D + (finrank ℚ B - finrank ℚ (LinearMap.range f)) := by
  have e := g.finrank_range_add_finrank_ker
  have t := h.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp hfg] at e
  rw [LinearMap.exact_iff.mp hgh, LinearMap.range_eq_top.mpr hh, finrank_top] at t
  omega

variable {X D : SchFT ℂ} (u : D ⟶ X)

private theorem h0_rank (Y : SchFT ℂ) (k : ℤ) (hk : 0 ≤ k) :
    finrank ℚ ((schemeMHS s 0 Y).W k) = Nat.card (ZerothHomotopy (points Y)) := by
  have hw : (schemeMHS s 0 Y).W k = ⊤ :=
    top_unique ((scheme_weights s 0 Y).2.ge.trans ((schemeMHS s 0 Y).monoW (by omega)))
  rw [hw, finrank_top, SmoothPair.h0_finrank]

/-- The relative long exact sequence, restricted to Wₖ. For k ≥ 0 the connecting
classes of the points contribute a space of dimension max(n − 1, 0). -/
theorem finite_pair_rank [PathConnectedSpace (points X)] [Finite (points D)]
    (k : ℤ) (hk : 0 ≤ k) :
    finrank ℚ ((relativeMHS s 1 u).W k) =
      finrank ℚ ((schemeMHS s 1 X).W k) + (Nat.card (points D) - 1) := by
  have h₀ := schemePair_weights s 0 u (j := 1) rfl k
  have h₁ := (schemePair_weights s 1 u (j := 2) rfl k).1
  have := discrete_h1 (points D)
  have surj : Function.Surjective ((relativeProjection s 1 u).weightMap k) :=
    fun x => (h₁ x).mp (Subsingleton.elim _ _)
  rw [rank_exact _ _ _ h₀.2.1 h₀.2.2 surj, h0_rank D k hk, component_card]
  rcases isEmpty_or_nonempty (points D) with he | he
  · simp [Nat.card_of_isEmpty]
  · have inj : Function.Injective ((schemePull s 0 u).weightMap k) := by
      intro a b e
      exact Subtype.ext (SmoothPair.pullH_injective s u (congrArg Subtype.val e))
    rw [LinearMap.finrank_range_of_inj inj, h0_rank X k hk, ← SmoothPair.h0_finrank s X,
      ← (constEquiv _ ℚ ℚ).finrank_eq, finrank_self]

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

end StackMHS.Examples
