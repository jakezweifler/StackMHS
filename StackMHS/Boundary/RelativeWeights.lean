module

public import StackMHS.Boundary.RelativeOrbit
public import StackMHS.Boundary.ActionNerve

/-!
# Weight zero of the compactly supported action nerve

The relative simplicial cone and the ordinary simplicial nerve can be used
on the two sides of duality. With a smooth stable compactification and a
permuted boundary cover having smooth intersections, signed orbit cochains
compute weight zero of the relative group. The duality input may be either
a perfect pairing of these simplicial groups or an equivariant perfect
pairing on the underlying scheme.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.Descent.SimplicialBetti
open scoped StackMHS.Betti

namespace StackMHS.Boundary

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
  {U : SchFT K} (A : Compactification U) (a : G →* End U)

namespace Compactified

/-- A visible compactification supplies the existence instance for the
chosen relative simplicial model. -/
abbrev nerveSupports (i : ℤ) : MHSCat.{0} :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  ActionNerve.compactlySupported s i a

abbrev nerveOrdinary (i : ℤ) := MHSCat.of (simplicialMHS s i (ActionNerve.nerve a))

abbrev nerveSupportIso (i : ℤ) : nerveSupports s A a i ≅ fixedSupports s A a i :=
  letI : Nonempty (Compactification U) := ⟨A⟩
  ActionNerve.compactlySupportedIso s i a

theorem nerve_nonnegative (i w : ℤ) (hw : w < 0) :
    (nerveSupports s A a i).str.W w = ⊥ :=
  (MHSCat.isZero_weight_iff _ w).mp
    (((MHSCat.isZero_weight_iff _ w).mpr (fixed_nonnegative s A a i w hw)).of_iso
      ((MHSCat.weight w).mapIso (nerveSupportIso s A a i)))

variable (d : ℕ) (k : ℤ)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
    (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))

/-- Transfer the restricted Tate pairing to the two simplicial realizations. -/
def nervePairing :
    MHS.Hom ((nerveOrdinary s a (2 * (d : ℤ) - k - 1)).str.tensor
      (nerveSupports s A a (k + 1)).str) (MHS.tate (-(d : ℤ))) :=
  (fixedPairing s A a d k p).comp
    ((ActionNerve.toInvariants s (2 * (d : ℤ) - k - 1) a).tensor
      (MHSCat.hom (nerveSupportIso s A a (k + 1)).hom))

theorem nervePairing_apply (x : nerveOrdinary s a (2 * (d : ℤ) - k - 1))
    (y : nerveSupports s A a (k + 1)) :
    nervePairing s A a d k p (x ⊗ₜ[ℚ] y) =
      p (ActionNerve.pull s (2 * (d : ℤ) - k - 1) a x ⊗ₜ[ℚ]
        (MHSCat.hom (nerveSupportIso s A a (k + 1)).hom y).val) := rfl

theorem nervePairing_perfect (he : EquivariantPairing s A a d k p)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    (TensorProduct.curry (nervePairing s A a d k p).toLinearMap).IsPerfPair := by
  have h := fixedPairing_perfect s A a d k p he hp
  let e := (MHSCat.forget.mapIso (ActionNerve.quotientIso s (2 * (d : ℤ) - k - 1) a)).toLinearEquiv
  let f := (MHSCat.forget.mapIso (nerveSupportIso s A a (k + 1))).toLinearEquiv
  exact LinearMap.IsPerfPair.compl₁₂ (TensorProduct.curry (fixedPairing s A a d k p).toLinearMap) e f

end Compactified

namespace ClosedFamily.LabelAction

open Compactified

variable {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
  (b : LabelAction D A.inclusion G)
  (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
  [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)

/-- Weight zero on the actual relative simplicial cohomology of the action. -/
def nerveWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (b.orbitComplex (Sp.pt s)).chains k hk ≃ₗ[ℚ]
      (nerveSupports s A a (k + 1)).str.W 0 :=
  (b.orbitWeightZeroEquiv s A a e sm k hk).trans
    ((MHSCat.weight 0 ⋙ MHSCat.forget).mapIso (nerveSupportIso s A a (k + 1)).symm).toLinearEquiv

theorem nerveWeightZeroEquiv_apply (k : ℤ) (hk : -1 ≤ k)
    (y : reducedCohomology (b.orbitComplex (Sp.pt s)).chains k hk) :
    MHSCat.hom (nerveSupportIso s A a (k + 1)).hom (b.nerveWeightZeroEquiv s A a e sm k hk y).val =
      (b.orbitWeightZeroEquiv s A a e sm k hk y).val := by
  let f := nerveSupportIso s A a (k + 1)
  change MHSCat.hom (f.inv ≫ f.hom) (b.orbitWeightZeroEquiv s A a e sm k hk y).val = _
  rw [Iso.inv_hom_id]
  rfl

variable (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (q : MHS.Hom ((nerveOrdinary s a (2 * (d : ℤ) - k - 1)).str.tensor
    (nerveSupports s A a (k + 1)).str) (MHS.tate (-(d : ℤ))))

local instance (n : ℕ) : FiniteDimensional ℚ ((b.orbitComplex (Sp.pt s)).chains.X n) :=
  b.finite_orbit_chains (Sp.pt s) n

/-- Comparison from a Tate pairing on the two simplicial realizations. -/
def relativeComparison :
    HB (Sp.pt s) ℚ (ActionNerve.nerve a) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  Boundary.comparison _ (nerveOrdinary s a) (nerveSupports s A a) d k hk q
    (b.nerveWeightZeroEquiv s A a e sm k hk)

theorem relativeComparison_surjective (hq : (TensorProduct.curry q.toLinearMap).IsPerfPair) :
    Function.Surjective (b.relativeComparison s A a e sm d k hk q) :=
  Boundary.comparison_surjective _ (nerveOrdinary s a) (nerveSupports s A a) d k hk q
    (b.nerveWeightZeroEquiv s A a e sm k hk) hq

theorem relativeComparison_ker (hq : (TensorProduct.curry q.toLinearMap).IsPerfPair) :
    LinearMap.ker (b.relativeComparison s A a e sm d k hk q) =
      (simplicialMHS s (2 * (d : ℤ) - k - 1) (ActionNerve.nerve a)).W (2 * (d : ℤ) - 1) :=
  Boundary.comparison_ker _ (nerveOrdinary s a) (nerveSupports s A a) d k hk q
    (b.nerveWeightZeroEquiv s A a e sm k hk) hq

def relativeTopWeightEquiv (hq : (TensorProduct.curry q.toLinearMap).IsPerfPair) :
    Filtered.Graded (simplicialMHS s (2 * (d : ℤ) - k - 1)
      (ActionNerve.nerve a)).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  Boundary.topWeightBoundaryEquiv _ (nerveOrdinary s a) (nerveSupports s A a) d k hk q
    (b.nerveWeightZeroEquiv s A a e sm k hk) hq (nerve_nonnegative s A a _ _ (by decide))

/-- The absolute-nerve map obtained by passing to invariant classes agrees
with the map from the induced pairing on the relative nerve. -/
theorem nerveComparison_eq
    (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) U).tensor
      (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ)))) :
    b.nerveComparison s A a e sm d k hk p =
      b.relativeComparison s A a e sm d k hk (nervePairing s A a d k p) := by
  apply Boundary.comparison_unique _ (nerveOrdinary s a) (nerveSupports s A a)
    d k hk (nervePairing s A a d k p) (b.nerveWeightZeroEquiv s A a e sm k hk)
  intro x y
  rw [nervePairing_apply, b.nerveWeightZeroEquiv_apply]
  exact b.orbitComparison_eval s A a e sm d k hk p
    (ActionNerve.toInvariants s _ a x) y

end ClosedFamily.LabelAction

end StackMHS.Boundary
