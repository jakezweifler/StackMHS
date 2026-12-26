module

public import StackMHS.Boundary.CellTower
public import StackMHS.Boundary.SchemeComparison
public import StackMHS.Weights.ConvergenceBottom

/-!
# Boundary comparison for a finite tower of formal cells

The geometric inputs are a tower starting at the empty cell, an injection
diagram of smooth quasi-projective schemes, and morphisms from the shifted
single schemes to the graded cones. We require injectivity of the induced
Betti maps, the alternating image condition in degree zero and compatibility
with the adjacent cone boundaries. The scheme at the cutoff has empty
analytic fiber.

This suffices to compute weight zero of the last cell. Only the bottom row
needs to be pure, since positive rows have strictly positive weights. The
stronger degeneration result for smooth projective levels is separate.
A perfect Tate pairing then gives the surjection, its kernel and the
identification of the top weight. Interpretation of the last cell as
compactly supported cohomology still belongs to the geometric application.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

universe v

namespace StackMHS.Boundary.BranchTower

open Weights StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] {l : ℕ} (X : SFTBranches (Sp K)) (s : K →+* ℂ)
  (T : Fin (l + 1) ⥤ (Cell (SchFT K))ᵒᵖ)
  (ι : ∀ p : ℕ, p < l → ((Cell.single (X.level p)).shift p ⟶ CellTower.graded T p))
  (hinj : ∀ (p : ℕ) (hp : p < l) (q : ℤ),
    Function.Injective (intervalPullback X s T ι p hp q))

omit [Geo.Mixed] in
private theorem weight_bot_of_injective {A B : MHSCat.{0}} (f : MHS.Hom A.str B.str)
    (hf : Function.Injective f.toLinearMap) (h : B.str.W 0 = ⊥) : A.str.W 0 = ⊥ := by
  apply Submodule.map_injective_of_injective hf
  rw [f.strictW, h, inf_bot_eq, Submodule.map_bot]

/-- The bottom row is pure even before specifying the image of the interval maps. -/
theorem pureBottom : PureBottom (sequence X s T ι hinj) := by
  intro p
  apply MHSCat.isPure_of_iso (CellTower.firstPageIso s T (supported X s T ι hinj) p 0).symm
  by_cases hp : p < l
  · have h : (cellMHS (Cell.single (X.level p)) s 0).IsPure 0 := by
      rw [scheme_zero_eq]
      exact singleH0_pure _ _
    exact h.of_injective (intervalHom X s T ι p hp 0) (hinj p hp 0)
  · exact MHSCat.isPure_of_isZero (interval_isZero s T p (le_of_not_gt hp) 0) 0

variable (smooth : ∀ p : ℕ, p < l → Smooth (X.level p).π)
  (qp : ∀ p : ℕ, p < l → IsQuasiProjective (X.level p).π)

include smooth qp in
/-- In the positive rows the geometric lower bound excludes weight zero. -/
theorem positiveHigherRows : PositiveHigherRows (sequence X s T ι hinj) := by
  intro p q hq
  let e := CellTower.firstPageIso s T (supported X s T ι hinj) p q
  apply weight_bot_of_injective (MHSCat.hom e.hom)
    ((MHSCat.mono_iff_injective e.hom).mp inferInstance)
  by_cases hp : p < l
  · let := smooth p hp
    let := qp p hp
    exact weight_bot_of_injective (A := MHSCat.of (cellMHS (CellTower.graded T p) s (p + q)))
      (B := (X.geometricRow s q).obj p) (intervalHom X s T ι p hp q) (hinj p hp q)
      (smoothQuasiProjective_lower s q (X.level p) 0 (by omega))
  · exact (MHSCat.isPure_of_isZero (interval_isZero s T p (le_of_not_gt hp) q)
      (q : ℤ)).below 0 (by omega)

/-- The actual Betti cohomology of the final stage, in every degree. -/
abbrev lastCohomology (m : ℤ) := MHSCat.of (cellMHS (CellTower.last T) s m)

variable (start : (T.obj ⊤).unop = Cell.empty _)

/-- Transport convergence along the reduced-to-augmented degree equality. -/
def abutmentAt (k : ℤ) (hk : -1 ≤ k) :
    Abutment (sequence X s T ι hinj) (augmentedDegree k hk) (lastCohomology s T (k + 1)) :=
  (abutment X s T ι hinj start (augmentedDegree k hk)).transport
    (eqToIso (congrArg (lastCohomology s T) (augmentedDegree_cast k hk)))

variable (hrange : ∀ (p : ℕ) (hp : p < l),
    LinearMap.range (intervalPullback X s T ι p hp 0) = (X.h0Row (Sp.pt s)).alternating p)
  (empty : IsEmpty ((X.level l).pt (Sp.pt s)))
  (comm : ∀ (p : ℕ) (hp : p + 1 < l) a,
    intervalPullback X s T ι (p + 1) hp 0 (connectingB s T p a) =
      ∑ i : Fin (p + 1), Branches.faceSign i • Cell.pullB (Sp.pt s) ℚ 0
        (Cell.singleMap (X.pull i.succAboveEmb))
        (intervalPullback X s T ι p (Nat.lt_of_succ_lt hp) 0 a))

/-- Cochain comparison derived entirely from the tower and the ordered schemes. -/
def dualIso :
    dualComplex (X.an (Sp.pt s)).components.chains ≅ rationalRow (sequence X s T ι hinj) 0 :=
  X.firstPageDualIso s (firstPageIso X s T ι hinj hrange empty)
    (firstPage_d X s T ι hinj hrange empty comm)

/-- Reduced cohomology equals weight zero of the last cell, without a
convergence, purity or degeneration assumption. -/
def weightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (X.an (Sp.pt s)).components.chains k hk ≃ₗ[ℚ]
      (lastCohomology s T (k + 1)).str.W 0 :=
  ((HomologicalComplex.homologyMapIso (dualIso X s T ι hinj hrange empty comm)
    (augmentedDegree k hk) ≪≫ rowHomologyIso _ 0 _).toLinearEquiv).trans
    ((abutmentAt X s T ι hinj start k hk).bottomWeightZeroEquiv
      (pureBottom X s T ι hinj) (positiveHigherRows X s T ι hinj smooth qp))

section Comparison

variable (H : ℤ → MHSCat.{v}) (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor
    (lastCohomology s T (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- The actual map to reduced homology obtained from the tower and pairing. -/
def comparison :
    H (2 * (d : ℤ) - k - 1) →ₗ[ℚ] reducedHomology (X.an (Sp.pt s)).components.chains k hk := by
  let := finiteDimensional_of_rowIso (dualIso X s T ι hinj hrange empty comm) (augmentedDegree k hk)
  exact Boundary.comparison _ H (lastCohomology s T) d k hk p
    (weightZeroEquiv X s T ι hinj smooth qp start hrange empty comm k hk)

theorem comparison_eval (x : H (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology (X.an (Sp.pt s)).components.chains k hk) :
    homologyToDual (X.an (Sp.pt s)).components.chains (augmentedDegree k hk)
      (comparison X s T ι hinj smooth qp start hrange empty comm H d k hk p x) z =
    p (x ⊗ₜ[ℚ] (weightZeroEquiv X s T ι hinj smooth qp start hrange empty comm k hk z :
      lastCohomology s T (k + 1))) := by
  let := finiteDimensional_of_rowIso (dualIso X s T ι hinj hrange empty comm) (augmentedDegree k hk)
  exact Boundary.comparison_eval _ H (lastCohomology s T) d k hk p
    (weightZeroEquiv X s T ι hinj smooth qp start hrange empty comm k hk) x z

include hp in
/-- The perfect pairing gives the boundary surjection with the stated
geometric hypotheses on the ordered branch schemes and the finite tower. -/
theorem comparison_surjective :
    Function.Surjective (comparison X s T ι hinj smooth qp start hrange empty comm H d k hk p) := by
  let := finiteDimensional_of_rowIso (dualIso X s T ι hinj hrange empty comm) (augmentedDegree k hk)
  exact Boundary.comparison_surjective _ H (lastCohomology s T) d k hk p
    (weightZeroEquiv X s T ι hinj smooth qp start hrange empty comm k hk) hp

include hp in
theorem comparison_ker :
    LinearMap.ker (comparison X s T ι hinj smooth qp start hrange empty comm H d k hk p) =
      (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ) - 1) := by
  let := finiteDimensional_of_rowIso (dualIso X s T ι hinj hrange empty comm) (augmentedDegree k hk)
  exact Boundary.comparison_ker _ H (lastCohomology s T) d k hk p
    (weightZeroEquiv X s T ι hinj smooth qp start hrange empty comm k hk) hp

/-- The top weight piece is identified with reduced homology of the signed
chain complex of branch components. -/
def topWeightEquiv :
    Filtered.Graded (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (X.an (Sp.pt s)).components.chains k hk := by
  let := finiteDimensional_of_rowIso (dualIso X s T ι hinj hrange empty comm) (augmentedDegree k hk)
  exact topWeightBoundaryEquiv _ H (lastCohomology s T) d k hk p
    (weightZeroEquiv X s T ι hinj smooth qp start hrange empty comm k hk) hp
    (cellMHS_nonnegative _ _ _ (-1) (by decide))

theorem comparison_factorization :
    (topWeightEquiv X s T ι hinj smooth qp start hrange empty comm H d k hk p hp).toLinearMap.comp
      ((H (2 * (d : ℤ) - k - 1)).str.projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound p hp (cellMHS_nonnegative _ _ _ (-1) (by decide)))).toLinearMap =
      comparison X s T ι hinj smooth qp start hrange empty comm H d k hk p := by
  let := finiteDimensional_of_rowIso (dualIso X s T ι hinj hrange empty comm) (augmentedDegree k hk)
  exact Boundary.comparison_factorization _ H (lastCohomology s T) d k hk p
    (weightZeroEquiv X s T ι hinj smooth qp start hrange empty comm k hk) hp
    (cellMHS_nonnegative _ _ _ (-1) (by decide))

end Comparison

end StackMHS.Boundary.BranchTower
