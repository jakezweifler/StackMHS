module

public import StackMHS.Weights.ConvergenceCechTop
public import StackMHS.Weights.ConvergenceKernel

/-!
# The kernel of restriction along a Čech presentation

Suppose the augmentation of the Čech nerve of U → X induces an isomorphism
on rational singular Hⁿ. The kernel of Hⁿ(X) → Hⁿ(U) has weights at most
2n−2. In degree one, if U is smooth quasi-projective, this kernel is
precisely W₀ and the two pullbacks to U ×ₓ U detect the image. If X is
also smooth quasi-projective, this describes all of H¹(X) as an equalizer.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open StackMHS.Betti StackMHS.Descent StackMHS.Descent.SimplicialBetti
open scoped StackMHS.Betti

namespace StackMHS.Weights.CechPower

open MHSCat

section Grading

variable {C : Type*} [Category* C] [HasFiniteLimits C] {A B : C}
  (p : A ⟶ B) (F : Cᵒᵖ ⥤ MHSCat.{0})

/-- Taking a grade of the matching complex gives the matching complex
of the graded functor. -/
def matchingGrWeightIso (w : ℤ) :
    (matchingComplex p F).map (grWeight w) ≅ matchingComplex p (F ⋙ grWeight w) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (((grWeight w).map_sub).symm.trans (Category.comp_id _).symm))

theorem matching_exact_of_high (k : ℤ) (hz : (F.obj (op A)).str.W k = ⊥)
    (h : ∀ w, k < w → IsLimit (pullbackFork p (F ⋙ grWeight w))) :
    (matchingComplex p F).Exact := by
  refine exact_of_grWeight_above _ k hz fun w hw => ?_
  exact ShortComplex.exact_of_iso (matchingGrWeightIso p F w).symm
    (matching_exact _ _ (h w hw))

/-- If there are no low weights in either the base or the cover, the
high-grade matching condition gives an equalizer before taking grades. -/
def matchingIsLimitOfHigh (k : ℤ) (hz : (F.obj (op A)).str.W k = ⊥)
    (hb : (F.obj (op B)).str.W k = ⊥)
    (h : ∀ w, k < w → IsLimit (pullbackFork p (F ⋙ grWeight w))) :
    IsLimit (pullbackFork p F) := by
  have e : Mono (matchingComplex p F).f := by
    apply (MHSCat.mono_iff_injective _).mpr
    rw [← LinearMap.ker_eq_bot]
    exact ((hom (F.map p.op)).ker_eq_weight_of_grWeight_injective k
      (fun w hw => (matching_linear _ _ (h w hw)).1) hz).trans hb
  exact Preadditive.isLimitForkOfKernelFork (f := F.map (pullback.snd p p).op)
    (g := F.map (pullback.fst p p).op) (matching_exact_of_high p F k hz h).fIsKernel

end Grading

variable {K : Type} [Field K] (s : K →+* ℂ) (p : Arrow (SchFT K))

/-- The descent hypothesis is only on the underlying rational comparison. -/
abbrev DescentAt (n : ℕ) : Prop :=
  Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ n p.augmentedCechNerve)

/-- The restriction map detects weights above 2n−2, even for a singular cover. -/
theorem comap_weight (n : ℕ) (hd : DescentAt s p n) :
    ((schemeMHS s n p.left).W (2 * n - 2)).comap (pullH ℚ (p.hom.an (Sp.pt s)) n) =
      (schemeMHS s n p.right).W (2 * n - 2) :=
  (schemePull s n p.hom).comap_weight_of_grWeight_injective _
    fun w hw => (topLinear s p n w (by omega) hd).1

theorem ker_le_weight (n : ℕ) (hd : DescentAt s p n) :
    LinearMap.ker (pullH ℚ (p.hom.an (Sp.pt s)) n) ≤ (schemeMHS s n p.right).W (2 * n - 2) :=
  (schemePull s n p.hom).ker_le_weight_of_grWeight_injective _
    fun w hw => (topLinear s p n w (by omega) hd).1

/-- Degree zero is always detected on the covering scheme. -/
theorem injective_zero (hd : DescentAt s p 0) :
    Function.Injective (pullH ℚ (p.hom.an (Sp.pt s)) 0) := by
  rw [← LinearMap.ker_eq_bot]
  exact bot_unique ((ker_le_weight s p 0 hd).trans
    (((schemeMHS s 0 p.right).monoW (by decide : 2 * ((0 : ℕ) : ℤ) - 2 ≤ -1)).trans
      (scheme_weights s 0 p.right).1.le))

variable [Smooth p.left.π] [IsQuasiProjective p.left.π]

/-- The only classes of degree one that can vanish on a smooth
quasi-projective cover are exactly the weight-zero classes. -/
theorem ker_one (hd : DescentAt s p 1) :
    LinearMap.ker (pullH ℚ (p.hom.an (Sp.pt s)) 1) = (schemeMHS s 1 p.right).W 0 :=
  (schemePull s 1 p.hom).ker_eq_weight_of_grWeight_injective 0
    (fun w hw => (topLinear s p 1 w (by omega) hd).1)
    (scheme_smooth_lower s 1 p.left 0 (by decide))

/-- Matching degree-one classes descend, with ambiguity precisely W₀. -/
theorem one_exact (hd : DescentAt s p 1) :
    (matchingComplex p.hom (schemeCohomology s 1)).Exact :=
  matching_exact_of_high _ _ 0 (scheme_smooth_lower s 1 p.left 0 (by decide))
    fun w hw => topIsLimit s p 1 w (by omega) hd

/-- A smooth quasi-projective base removes the ambiguity in descent. -/
def oneIsLimit [Smooth p.right.π] [IsQuasiProjective p.right.π]
    (hd : DescentAt s p 1) : IsLimit (pullbackFork p.hom (schemeCohomology s 1)) :=
  matchingIsLimitOfHigh _ _ 0 (scheme_smooth_lower s 1 p.left 0 (by decide))
    (scheme_smooth_lower s 1 p.right 0 (by decide))
    fun w hw => topIsLimit s p 1 w (by omega) hd

theorem oneLinear [Smooth p.right.π] [IsQuasiProjective p.right.π]
    (hd : DescentAt s p 1) :
    Function.Injective (pullH ℚ (p.hom.an (Sp.pt s)) 1) ∧
    Function.Exact (pullH ℚ (p.hom.an (Sp.pt s)) 1)
      (pullH ℚ ((pullback.snd p.hom p.hom).an (Sp.pt s)) 1 -
        pullH ℚ ((pullback.fst p.hom p.hom).an (Sp.pt s)) 1) :=
  matching_linear _ _ (oneIsLimit s p hd)

end StackMHS.Weights.CechPower
