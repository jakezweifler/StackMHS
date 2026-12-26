module

public import StackMHS.Boundary.CoverGraph
public import StackMHS.Boundary.Pair
public import StackMHS.Geometry.Proj.BaseChange

/-!
# Weight zero of a union of two smooth closed strata

Strict Mayer–Vietoris computes W₀ of the union from H⁰ of the two pieces and
of their overlap. If the ambient scheme is smooth quasi-projective, the
relative connecting map shifts this calculation up by one degree. Neither
the union nor the ambient embedding is assumed to have a particular local
normal form.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.BinaryClosedCover

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] {Z X : SchFT K} (C : BinaryClosedCover Z)
  [Geo.Mixed] (s : K →+* ℂ)

/-- Degree-zero classes on the union are determined by their restrictions. -/
theorem restrict_injective : Function.Injective (C.restrict s 0).toLinearMap := by
  apply LinearMap.ker_eq_bot.mp
  rw [(C.exact_connecting_restrict s (-1) (show (-1 : ℤ) + 1 = 0 by decide)).linearMap_ker_eq]
  have := cohom_subsingleton_neg (X := C.overlap.pt (Sp.pt s)) (A := ℚ) (i := -1) (by decide)
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro x
  rw [Subsingleton.elim x 0, map_zero]
  rfl

/-- Mayer–Vietoris carries H⁰ of the overlap into W₀ of the union in degree one. -/
def edgeDelta : H0 s C.overlap →ₗ[ℚ] (singularMHS s 1 Z).W 0 :=
  (C.connecting s 0 rfl).toLinearMap.codRestrict _ (fun x =>
    (C.connecting s 0 rfl).mapW 0
      ⟨x, by rw [SmoothPair.h0_top]; exact Submodule.mem_top, rfl⟩)

@[simp] theorem edgeDelta_apply (x : H0 s C.overlap) :
    (C.edgeDelta s x).val = C.connecting s 0 rfl x := rfl

/-- The kernel consists exactly of differences of vertex classes. -/
theorem edgeDelta_ker :
    LinearMap.ker (C.edgeDelta s) = LinearMap.range (C.difference s 0).toLinearMap := by
  ext a
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    exact ((C.exact_difference_connecting s 0 rfl) a).mp (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (((C.exact_difference_connecting s 0 rfl) a).mpr h)

section Positive

variable [IsQuasiProjective Z.π] [Smooth C.left.π] [Smooth C.right.π]

theorem pieces_positive (i : ℤ) (hi : 0 < i) : (C.pieces s i).W 0 = ⊥ := by
  have : IsQuasiProjective C.left.π := by
    rw [← C.leftIn.over]
    exact IsQuasiProjective.comp_isImmersion _ _
  have : IsQuasiProjective C.right.π := by
    rw [← C.rightIn.over]
    exact IsQuasiProjective.comp_isImmersion _ _
  rw [pieces, MHS.prod_W, SmoothPair.positive s C.left i hi, SmoothPair.positive s C.right i hi]
  exact Submodule.prod_bot

/-- Every positive-degree weight-zero class on the union comes from
weight zero on the overlap. -/
theorem connecting_surjective (i j : ℤ) (h : i + 1 = j) (hj : 0 < j) :
    Function.Surjective ((C.connecting s i h).weightMap 0) := by
  intro a
  apply ((C.weight_exact s i h 0).2.2 a).mp
  apply Subtype.ext
  have hx := ((C.restrict s j).weightMap 0 a).property
  exact (C.pieces_positive s j hj).le hx

theorem edgeDelta_surjective : Function.Surjective (C.edgeDelta s) := by
  intro a
  obtain ⟨x, hx⟩ := C.connecting_surjective s 0 1 rfl (by decide) a
  exact ⟨x.val, hx⟩

/-- The cokernel of the actual difference map computes weight zero on the union. -/
def unionOneEquiv :
    (H0 s C.overlap ⧸ LinearMap.range (C.difference s 0).toLinearMap) ≃ₗ[ℚ]
      (singularMHS s 1 Z).W 0 :=
  (Submodule.quotEquivOfEq _ _ (C.edgeDelta_ker s).symm).trans
    ((C.edgeDelta s).quotKerEquivOfSurjective (C.edgeDelta_surjective s))

@[simp] theorem unionOneEquiv_apply (x : H0 s C.overlap) :
    C.unionOneEquiv s ((LinearMap.range (C.difference s 0).toLinearMap).mkQ x) =
      C.edgeDelta s x := by
  change C.unionOneEquiv s (Submodule.Quotient.mk x) = _
  rw [unionOneEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

variable [Smooth C.overlap.π]

include C in
theorem union_higher_bot (j : ℤ) (hj : 2 ≤ j) : (singularMHS s j Z).W 0 = ⊥ := by
  have : IsQuasiProjective C.left.π := by
    rw [← C.leftIn.over]
    exact IsQuasiProjective.comp_isImmersion _ _
  have : IsQuasiProjective C.overlap.π := by
    rw [← C.toLeft.over]
    exact IsQuasiProjective.comp_isImmersion _ _
  apply bot_unique
  intro x hx
  obtain ⟨a, ha⟩ := C.connecting_surjective s (j - 1) j (by omega) (by omega) ⟨x, hx⟩
  have h : a = 0 := by
    apply Subtype.ext
    exact (SmoothPair.positive s C.overlap (j - 1) (by omega)).le a.property
  rw [h, map_zero] at ha
  exact congrArg Subtype.val ha.symm

end Positive

variable (u : Z ⟶ X) [Smooth X.π] [IsQuasiProjective X.π]

/-- In degrees ≥ 1 the relative boundary identifies weight zero of the closed
subscheme with weight zero of the pair one degree higher. -/
def shiftWeightZero (i j : ℤ) (h : i + 1 = j) (hi : 0 < i) :
    (singularMHS s i Z).W 0 ≃ₗ[ℚ] (relativeMHS s j u).W 0 := by
  refine LinearEquiv.ofBijective ((relativeDelta s i u h).weightMap 0)
    ⟨?_, SmoothPair.weightDelta_surjective s u i j h (by omega)⟩
  apply LinearMap.ker_eq_bot.mp
  rw [(relative_weight_exact s i u h 0).2.1.linearMap_ker_eq]
  apply LinearMap.range_eq_bot.mpr
  apply LinearMap.ext
  intro a
  have ha : a = 0 := Subtype.ext ((SmoothPair.positive s X i hi).le a.property)
  rw [ha, map_zero]
  rfl

@[simp] theorem shiftWeightZero_apply (i j : ℤ) (h : i + 1 = j) (hi : 0 < i)
    (x : (singularMHS s i Z).W 0) :
    (shiftWeightZero s u i j h hi x).val = δH ℚ (u.an (Sp.pt s)) h x.val := rfl

variable [IsQuasiProjective Z.π] [Smooth C.left.π] [Smooth C.right.π] [Smooth C.overlap.π]

include C in
theorem relative_higher_bot (j : ℤ) (hj : 3 ≤ j) : (relativeMHS s j u).W 0 = ⊥ := by
  apply bot_unique
  intro x hx
  obtain ⟨a, ha⟩ := SmoothPair.weightDelta_surjective s u (j - 1) j (by omega) (by omega) ⟨x, hx⟩
  have h : a = 0 := Subtype.ext ((C.union_higher_bot s (j - 1) (by omega)).le a.property)
  rw [h, map_zero] at ha
  exact congrArg Subtype.val ha.symm

end StackMHS.Boundary.BinaryClosedCover
