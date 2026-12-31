module

public import StackMHS.Betti.Classical.Comparison
public import StackMHS.Betti.Classical.Pullback
public import StackMHS.Betti.Classical.Classes
public import StackMHS.Betti.Singular.PullH

/-!
# Naturality of the comparison with singular cohomology

Both pullbacks are defined independently. On a continuous simplex the two
formulas agree by postcomposition, and the square passes to cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace StackMHS.Singular

universe u

/-- The map on rational singular cohomology induced by mathlib's singular functor. -/
abbrev pull {X Y : TopCat.{u}} (f : X ⟶ Y) (k : ℕ) : HsingQ Y k ⟶ HsingQ X k :=
  singularCohomologyPullback (ModuleCat.of ℚ (ULift.{u} ℚ)) f k

section Square

variable {X Y : TopCat.{u}} {X' Y' : Type} [TopologicalSpace X'] [TopologicalSpace Y']
    (a : X ≃ₜ X') (b : Y ≃ₜ Y') (f : X ⟶ Y) (g : C(X', Y'))
    (sq : ∀ x, b (f x) = g (a x))

include sq in
theorem bettiEval_pull (n : ℕ) (c : (singularCochains (ModuleCat.of ℚ (ULift.{u} ℚ)) Y).X n) :
    bettiEval a n ((singularPullback (ModuleCat.of ℚ (ULift.{u} ℚ)) f).f n c) =
      (Betti.pull ℚ g).f (n:ℤ) (bettiEval b n c) := by
  apply Betti.eval_ext n rfl
  intro s
  rw [Betti.eval_pull g rfl]
  let M := ModuleCat.of ℚ (ULift.{u} ℚ)
  let σ := ((simplexHomeo n).continuousMapCongr a).symm s
  let τ := ((simplexHomeo n).continuousMapCongr b).symm (g.comp s)
  have h : f.hom.comp σ = τ := by
    ext t
    apply b.injective
    change b (f (a.symm (s (simplexHomeo n t)))) = b (b.symm (g (s (simplexHomeo n t))))
    rw [sq, a.apply_symm_apply, b.apply_symm_apply]
  change (AddEquiv.ulift : ULift.{u} ℚ ≃+ ℚ)
      ((singularDegreewiseContinuousFunctionIso M X n).hom ((singularPullback M f).f n c) σ) =
    AddEquiv.ulift ((singularDegreewiseContinuousFunctionIso M Y n).hom c τ)
  rw [singularDegreewiseContinuousFunctionIso_pullback, h]

include sq in
theorem bettiEquiv_natural (k : ℕ) (x : HsingQ Y k) :
    bettiEquiv a k (pull f k x) = Betti.pullH ℚ g k (bettiEquiv b k x) :=
  CochainComparison.equiv_natural _ _ (bettiEval b) (bettiEval_d b) _ k
    _ _ (bettiEval a) (bettiEval_d a) _ (singularPullback _ f) (Betti.pull ℚ g)
    (bettiEval_pull a b f g sq k) x

end Square

/-- On small spaces this is the natural comparison without auxiliary homeomorphisms. -/
theorem cohomEquiv_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) (x : HsingQ Y k) :
    cohomEquiv X k (pull f k x) = Betti.pullH ℚ f.hom k (cohomEquiv Y k x) :=
  bettiEquiv_natural (.refl X) (.refl Y) f f.hom (fun _ => rfl) k x

end StackMHS.Singular
