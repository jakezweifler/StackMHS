module

public import StackMHS.Weights.ConvergenceBounds

/-!
# Mixed bounds on the abutment

When row q has weights from q through 2q, the image of the first q+1 rows
contains W_q and lies inside W_{2q}. For q = 0 this is equality. The
graded pieces of weights zero and one each come from a single row of E₁,
so passage to E₂ already computes them.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace StackMHS.Weights.Abutment

open MHSCat

variable {E E' : CohomologicalSpectralSequenceNat MHSCat.{u} 1} {n : ℕ}
  {H H' : MHSCat.{u}} (A : Abutment E n H) (B : Abutment E' n H') (h : RowBounds E)

include h in
/-- The filtration step contributed by rows 0 through q has weights in [0,2q]. -/
theorem step_bounds {q : ℕ} (hq : q ≤ n) :
    WeightsBetween (A.filtration.obj (q + 1)) 0 (2 * (q : ℤ)) := by
  intro w hw
  apply A.isZero_before (grWeight w) (Nat.succ_le_succ hq)
  intro j hj
  exact h.page (n + 2) (by omega) (diagonal n j) w (by dsimp [diagonal]; omega)

include A h in
theorem total_bounds : WeightsBetween H 0 (2 * (n : ℤ)) := by
  have := A.top
  exact (A.step_bounds h le_rfl).of_iso (asIso (A.filtration.ι.app (n + 1))).symm

include h in
/-- Applying W_q removes all contributions of rows strictly above q. -/
theorem isIso_weight_step {q : ℕ} (hq : q ≤ n) :
    IsIso ((weight q).map (A.filtration.ι.app (q + 1))) :=
  A.isIso_after (weight q) (Nat.succ_le_succ hq) fun j _ hj =>
    (isZero_weight_iff _ _).mpr ((h.page (n + 2) (by omega) (diagonal n j)).lower q
      (by dsimp [diagonal]; omega))

include h in
theorem weight_le_range {q : ℕ} (hq : q ≤ n) :
    H.str.W q ≤ LinearMap.range (hom (A.filtration.ι.app (q + 1))).toLinearMap := by
  let f := A.filtration.ι.app (q + 1)
  have : IsIso ((weight q).map f) := A.isIso_weight_step h hq
  intro x hx
  obtain ⟨y, hy⟩ := (MHSCat.epi_iff_surjective ((weight q).map f)).mp inferInstance
    (⟨x, hx⟩ : H.str.W q)
  exact ⟨y.val, congrArg Subtype.val hy⟩

include h in
theorem range_le_weight {q : ℕ} (hq : q ≤ n) :
    LinearMap.range (hom (A.filtration.ι.app (q + 1))).toLinearMap ≤ H.str.W (2 * q) := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ (A.filtration.obj (q + 1)).str.W (2 * q) := by
    rw [(A.step_bounds h hq).upper _ le_rfl]
    exact Submodule.mem_top
  exact ((hom (A.filtration.ι.app (q + 1))).weightMap (2 * q) ⟨x, hx⟩).property

include h in
/-- In weight zero the two bounds coincide. -/
theorem weightZero_eq_range :
    H.str.W 0 = LinearMap.range (hom (A.filtration.ι.app 1)).toLinearMap :=
  le_antisymm (A.weight_le_range h (Nat.zero_le n)) (by
    simpa only [Nat.cast_zero, mul_zero] using A.range_le_weight h (Nat.zero_le n))

variable {k : ℕ} (hk : k ≤ 1) (hkn : k ≤ n)

/-- The low weight grades need only the first differential. -/
def lowGrWeightIso :
    (grWeight k).obj ((E.page 1).homology (diagonal n k)) ≅ (grWeight k).obj H :=
  A.singleRowIso (grWeight k) hkn (h.grWeight_singleRow hk)

@[reassoc]
theorem lowGrWeightIso_naturality (φ : A.Hom B) (h' : RowBounds E') :
    (grWeight k).map (HomologicalComplex.homologyMap (φ.pages.hom 1) (diagonal n k)) ≫
        (B.lowGrWeightIso h' hk hkn).hom =
      (A.lowGrWeightIso h hk hkn).hom ≫ (grWeight k).map φ.abutment.hom :=
  singleRowIso_naturality (grWeight k) A B hkn (h.grWeight_singleRow hk)
    φ (h'.grWeight_singleRow hk)

end StackMHS.Weights.Abutment
