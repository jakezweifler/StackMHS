module

public import StackMHS.Weights.ConvergenceCechEqualizer
public import StackMHS.Weights.ConvergenceAugmented

/-!
# From rational Čech descent to exactness in the upper weight grades

The descent comparison is required only in degree n. In that degree
we recover injectivity and exactness on the actual rational graded maps
from the equalizer in mixed Hodge structures. The matching differential
is the second projection pullback minus the first.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialBetti
open scoped Simplicial

namespace StackMHS.Weights.CechPower

open MHSCat SimplicialTower

section Matching

variable {C : Type*} [Category* C] [HasFiniteLimits C] {A B : C}
  (p : A ⟶ B) (F : Cᵒᵖ ⥤ MHSCat.{0})

/-- The first two arrows in the Čech complex, with their natural signs. -/
abbrev matchingComplex : ShortComplex MHSCat.{0} :=
  ShortComplex.mk (F.map p.op) (F.map (pullback.snd p p).op - F.map (pullback.fst p p).op)
    (by rw [Preadditive.comp_sub, pullback_condition, sub_self])

theorem matching_exact (h : IsLimit (pullbackFork p F)) : (matchingComplex p F).Exact :=
  (matchingComplex p F).exact_of_f_is_kernel
    (Preadditive.isLimitKernelForkOfFork h)

theorem matching_linear (h : IsLimit (pullbackFork p F)) :
    Function.Injective (hom (F.map p.op)).toLinearMap ∧
    Function.Exact (hom (F.map p.op)).toLinearMap
      ((hom (F.map (pullback.snd p p).op)).toLinearMap -
        (hom (F.map (pullback.fst p p).op)).toLinearMap) := by
  refine ⟨(MHSCat.mono_iff_injective _).mp (mono_of_isLimit_fork h), ?_⟩
  have he := (exact_iff _).mp (matching_exact p F h)
  change Function.Exact (hom (F.map p.op)).toLinearMap
    (hom (F.map (pullback.snd p p).op - F.map (pullback.fst p p).op)).toLinearMap at he
  rw [sub_eq_add_neg] at he ⊢
  exact he

/-- Matching classes descend uniquely, on underlying rational vector spaces. -/
theorem matching_existsUnique (h : IsLimit (pullbackFork p F)) (x : F.obj (op A))
    (hx : (hom (F.map (pullback.snd p p).op)).toLinearMap x =
      (hom (F.map (pullback.fst p p).op)).toLinearMap x) :
    ∃! y : F.obj (op B), (hom (F.map p.op)).toLinearMap y = x := by
  obtain ⟨hinj, hex⟩ := matching_linear p F h
  obtain ⟨y, hy⟩ := (hex x).mp (sub_eq_zero.mpr hx)
  exact ⟨y, hy, fun z hz => hinj (hz.trans hy.symm)⟩

end Matching

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (p : Arrow (SchFT K))
  (n : ℕ) (w : ℤ) (hw : 2 * (n : ℤ) - 1 ≤ w)
  (hd : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ n p.augmentedCechNerve))

/-- Equalizer on the original arrow and its pullback projections. -/
def schemeGradeIsLimit : IsLimit (pullbackFork p.hom (schemeGrade s n w)) :=
  pullbackIsLimit p.hom (schemeGrade s n w)
    (augmentationPull_condition s p.augmentedCechNerve n w)
    (augmentationIsLimit s p.augmentedCechNerve n w hw hd)

end StackMHS.Weights.CechPower
