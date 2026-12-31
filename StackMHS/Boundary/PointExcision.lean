module

public import StackMHS.Boundary.FinitePair

/-!
# Proper excision over one complex point

For a proper excision square above a point, compare H¹ of the target
with relative H¹ upstairs. When the exceptional fiber is finite and the
source is path connected, only weight zero can change. No assumption
on the dimension of the schemes or the number of branches is needed.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti
open scoped StackMHS.Betti

namespace StackMHS.Boundary.PointExcision

open StackMHS.Betti.First StackMHS.Boundary.FinitePair
open StackMHS.MHS (graded_rank weight_rank_iso)

local notation "s" => RingHom.id ℂ

abbrev pointScheme := SFT.base (Sp ℂ)

variable {C U E : SchFT ℂ} (a : E ⟶ U) (v : pointScheme ⟶ C) (ν : U ⟶ C)

local instance (i : ℤ) : FiniteDimensional ℚ (cohom ℚ (points pointScheme) i) :=
  finiteCohom (Sp.pt s) i pointScheme

local instance (i : ℤ) : FiniteDimensional ℚ (relCohom ℚ (v.an (Sp.pt s)) i) :=
  finiteRelCohom (Sp.pt s) i v

/-- The relative projection H¹(C, {v}) → H¹(C) is an isomorphism.
Constants restrict surjectively to the point and a point has no H¹. -/
def forgetPoint : MHSCat.of (relativeMHS s 1 v) ≅ MHSCat.of (schemeMHS s 1 C) := by
  let x : points pointScheme := SFT.basePt (Sp.pt s)
  have : PathConnectedSpace (points pointScheme) :=
    ⟨⟨x⟩, fun y z => by rw [Subsingleton.elim y z]⟩
  have onto : Function.Surjective (singularPull s 0 v).toLinearMap := by
    intro y
    refine ⟨constClass _ (value x y), ?_⟩
    exact (pullH_constClass ℚ (v.an (Sp.pt s)) _).trans (constClass_value x y)
  have hi : Function.Injective (relativeProjection s 1 v).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, ← le_bot_iff]
    intro y hy
    obtain ⟨c, rfl⟩ := ((relative_exact s 0 v rfl).2.2 y).mp hy
    obtain ⟨d, rfl⟩ := onto c
    exact (relative_exact s 0 v rfl).2.1.apply_apply_eq_zero d
  have := discrete_h1 (points pointScheme)
  have hs : Function.Surjective (relativeProjection s 1 v).toLinearMap :=
    fun y => ((relative_exact s 1 v rfl).1 y).mp (Subsingleton.elim _ _)
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom (relativeProjection s 1 v)) ⟨hi, hs⟩
  exact asIso (MHSCat.ofHom (relativeProjection s 1 v))

variable [IsClosedImmersion a.hom] (exc : IsProperExcision v.hom ν.hom)
    (overPoint : ν.hom ⁻¹' Set.range v.hom ⊆ Set.range a.hom)
    (square : E.toBase ≫ v = a ≫ ν)

/-- Away from v the square induces bijections on field-valued points.
Proper excision compares the two pairs. Forgetting the one-point boundary
on C gives the stated isomorphism. -/
def relativeIso :
    MHSCat.of (H1 C) ≅ MHSCat.of (relativeMHS s 1 a) :=
  classicalIso s 1 C ≪≫ (forgetPoint v).symm ≪≫
    relativeProperIso s 1 a v ν E.toBase exc overPoint square

variable [Finite (points E)]

include exc overPoint square in
/-- Pullback along the proper modification is surjective. -/
theorem pull_surjective : Function.Surjective (classicalPull s 1 ν).toLinearMap := by
  have := discrete_h1 (points E)
  have hq : Function.Surjective (relativeProjection s 1 a).toLinearMap :=
    fun y => ((relative_exact s 1 a rfl).1 y).mp (Subsingleton.elim _ _)
  have hp : Function.Surjective (relativePull s 1 a v ν E.toBase square).toLinearMap :=
    ((MHSCat.isIso_iff_bijective _).mp
      (relativeProper_isIso s 1 a v ν E.toBase square exc overPoint)).surjective
  let e := Singular.cohomEquiv (TopCat.of (points U)) 1
  let d := Singular.cohomEquiv (TopCat.of (points C)) 1
  intro y
  obtain ⟨x, hx⟩ := hq (e y)
  obtain ⟨z, rfl⟩ := hp x
  have h := DFunLike.congr_fun
    (congrArg MHS.Hom.toLinearMap (relativeProjection_natural s 1 a v ν E.toBase square)) z
  refine ⟨d.symm (relativeProjection s 1 v z), e.injective ?_⟩
  rw [classicalPull_linear, Singular.cohomEquiv_natural]
  change pullH ℚ _ _ (d (d.symm _)) = e y
  rw [LinearEquiv.apply_symm_apply]
  exact h.symm.trans hx

variable [PathConnectedSpace (points U)]

include exc overPoint square in
/-- Each nonnegative weight step gains the dimension of the functions
on the exceptional fiber modulo constants. -/
theorem step (k : ℤ) (hk : 0 ≤ k) :
    finrank ℚ ((H1 C).W k) = finrank ℚ ((H1 U).W k) + (Nat.card (points E) - 1) := by
  have e := weight_rank_iso (relativeIso a v ν exc overPoint square) k
  change finrank ℚ ((H1 C).W k) = finrank ℚ ((relativeMHS s 1 a).W k) at e
  rw [e, finite_pair_rank a k hk, classical_rank]

include exc overPoint square in
theorem positive_rank (k : ℤ) (hk : 0 < k) :
    multiplicity C k = multiplicity U k := by
  have e := graded_rank (H1 C) k
  rw [step a v ν exc overPoint square _ (show 0 ≤ k - 1 by omega),
    step a v ν exc overPoint square _ hk.le] at e
  have h := graded_rank (H1 U) k
  unfold StackMHS.Betti.First.multiplicity
  omega

/-- The positive grades are identified as Hodge structures by ν*. -/
def positiveIso (k : ℤ) (hk : 0 < k) :
    MHSCat.of ((H1 C).grWeight k) ≅ MHSCat.of ((H1 U).grWeight k) := by
  let f := classicalPull s 1 ν
  have surj : Function.Surjective (f.grWeightHom k).toLinearMap :=
    Filtered.graded_surjective f.isStrictW
      (pull_surjective a v ν exc overPoint square) k
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (positive_rank a v ν exc overPoint square k hk)).mpr surj
  have := MHSCat.isIso_of_bijective (MHSCat.ofHom (f.grWeightHom k)) ⟨inj, surj⟩
  exact asIso (MHSCat.ofHom (f.grWeightHom k))

include exc overPoint square in
/-- When the source has no weight zero in H¹, the pullback kernel is precisely W₀. -/
theorem kernel (h₀ : finrank ℚ ((H1 U).W 0) = 0) :
    LinearMap.ker (classicalPull s 1 ν).toLinearMap = (H1 C).W 0 := by
  have h₁ := step a v ν exc overPoint square 0 le_rfl
  have h₂ := step a v ν exc overPoint square 2 (by decide)
  let f := classicalPull s 1 ν
  have le : (H1 C).W 0 ≤ LinearMap.ker f.toLinearMap := by
    intro x hx
    exact (Submodule.finrank_eq_zero.mp h₀).le (f.mapW 0 ⟨x, hx, rfl⟩)
  have e := f.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (pull_surjective a v ν exc overPoint square),
    finrank_top] at e
  rw [← classical_total, ← classical_total] at h₂
  have hker : finrank ℚ (LinearMap.ker f.toLinearMap) = Nat.card (points E) - 1 := by
    change finrank ℚ (HsingQ (TopCat.of (points U)) 1) + finrank ℚ (LinearMap.ker f.toLinearMap) =
      finrank ℚ (HsingQ (TopCat.of (points C)) 1) at e
    omega
  rw [h₀, zero_add] at h₁
  exact (Submodule.eq_of_le_of_finrank_eq le (h₁.trans hker.symm)).symm

end StackMHS.Boundary.PointExcision
