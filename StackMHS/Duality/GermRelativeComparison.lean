module

public import StackMHS.Duality.GermRelativeContraction
public import StackMHS.Duality.GermRelativeTotal

/-!
# Invariant vanishing cohomology of cartesian closed pairs

The comparison map is defined without choosing a cutoff. A normalized
cutoff on the ambient diagram suffices to prove bijectivity. In particular
there is no properness hypothesis on the source map.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Relative

variable {S : Scheme.{0}} (s : S.pt ℂ) (X : Arrow (SimplicialObject (SFT S)))

/-- Include an invariant cochain using only the ambient vertex coordinate. -/
def comparison (n : ℕ) : invariant s X ⟶ₖ Cx.fiber (pullback s X n) :=
  (toTotalFiber s X n).comp (fromInvariant (diagram s) (augment X) n)

theorem comparison_fst {n : ℕ} {a : ℤ} (x : (invariant s X).E a)
    (i : Fin (n+1)) (q : ℤ) :
    (Cx.fiber.fst ((comparison s X n).f a x)).val i q =
      (subcomplex s X i.val).val (((fromInvariant (diagram s) (augment X) n).f a x).val i q) :=
  Cell.fst_cohFiberIso (obj n (levels X)) (restriction s)
    (((obj n (levels X)).cohNat (inclusion s)).f a
      ((fromInvariant (diagram s) (augment X) n).f a x)) i q

theorem comparison_snd (n : ℕ) {a : ℤ} (x : (invariant s X).E a) :
    Cx.fiber.snd ((comparison s X n).f a x) = 0 := by
  refine Cell.coh_ext fun i q => ?_
  obtain ⟨q,rfl⟩ : ∃ p, q = p-1 := ⟨q+1,by omega⟩
  have he := Cell.snd_cohFiberIso (obj n (levels X)) (restriction s)
    (((obj n (levels X)).cohNat (inclusion s)).f a
      ((fromInvariant (diagram s) (augment X) n).f a x)) i q
  exact he.trans (zsmul_zero _)

variable [∀ i : ℕ, IsClosedImmersion (X.hom.app (op ⦋i⦌)).hom]
    (h : Faces X.right) (hp : IsCartesian X.hom)
    {c : (cochains (level s X.right 0)).E 0} (hn : Normalized s h c)

include hp hn in
theorem comparison_bijective {n : ℕ} {a : ℤ} (ha : a < (n : ℤ)) :
    Function.Bijective ((comparison s X n).H a) := by
  rw [comparison, Cx.Hom.comp_H]
  exact (toTotalFiber_qiso s X n a).comp (inv_bijective h hp hn ha)

/-- Comparison in the finite stable range. -/
def compare {n : ℕ} {a : ℤ} (ha : a < (n : ℤ)) :
    (invariant s X).H a ≃ₗ[ℚ] (Cx.fiber (pullback s X n)).H a :=
  LinearEquiv.ofBijective ((comparison s X n).H a).toRatLinearMap
    (comparison_bijective s X h hp hn ha)

/-- Specialization to the truncation used for the relative mixed Hodge structure. -/
def compareStable (a : ℤ) :
    (invariant s X).H a ≃ₗ[ℚ] (Cx.fiber (pullback s X (stableLevel 0 a))).H a :=
  compare s X h hp hn (by simpa only [add_zero] using
    (show a < (stableLevel 0 a : ℤ) + 0 from stableLevel_le.mp le_rfl))

end StackMHS.Betti.GermSum.Relative
