module

public import StackMHS.Hodge.ActionInvariants
public import StackMHS.Hodge.ExactFunctor
public import StackMHS.Boundary.OrbitComparison

/-!
# Boundary comparison from the cohomology of a finite action nerve

Let a finite group act on U and compatibly on a smooth quasi-projective
compactification, permuting a finite closed cover of its boundary with
smooth intersections. The signed chains of the symmetric Δ-complex of
orbit strata compute the target. The only duality input is an equivariant
perfect Tate pairing for the scheme U. The source is the actual stable
cohomology of its action nerve, with the geometric MHS.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open OAI.NumberTheory.Transcendence StackMHS.Betti StackMHS.Descent.SimplicialBetti
open scoped StackMHS.Betti

namespace StackMHS

theorem MHSCat.iso_comap_weight {X Y : MHSCat.{0}} (e : X ≅ Y) (w : ℤ) :
    (Y.str.W w).comap (hom e.hom).toLinearMap = X.str.W w := by
  have h := (isIso_iff_bijective e.hom).mp (by infer_instance)
  have hm := (hom e.hom).strictW w
  rw [LinearMap.range_eq_top.mpr h.surjective, top_inf_eq] at hm
  rw [← hm, Submodule.comap_map_eq_of_injective h.injective]

namespace Boundary.ClosedFamily.LabelAction

open Compactified (supports EquivariantPairing)

variable {G K : Type} [Group G] [Finite G] [Field K] (s : K →+* ℂ)
    {U : SchFT K} (A : Compactification U) (a : G →* End U)
    {ι : Type} [Finite ι] {D : ClosedFamily A.boundary ι}
    (b : LabelAction D A.inclusion G)
    (e : ∀ g, A.j ≫ (b.ambient g).asHom = (a g).asHom ≫ A.j)
    [Smooth A.ambient.π] [IsQuasiProjective A.ambient.π] (sm : D.SmoothIntersections)
    (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
    (p : MHS.Hom ((schemeMHS s (2 * (d : ℤ) - k - 1) U).tensor
      (supports s A (k + 1)).str) (MHS.tate (-(d : ℤ))))
    (he : EquivariantPairing s A a d k p)
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- Restrict to U and then compare the resulting invariant class. -/
def nerveComparison :
    HB (Sp.pt s) ℚ (ActionNerve.nerve a) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  (b.orbitComparison s A a e sm d k hk p).comp
    (ActionNerve.toInvariants s (2 * (d : ℤ) - k - 1) a).toLinearMap

include he hp in
theorem nerveComparison_surjective :
    Function.Surjective (b.nerveComparison s A a e sm d k hk p) :=
  (b.orbitComparison_surjective s A a e sm d k hk p he hp).comp
    (ActionNerve.bijective s _ a).surjective

include he hp in
theorem nerveComparison_ker :
    LinearMap.ker (b.nerveComparison s A a e sm d k hk p) =
      (simplicialMHS s (2 * (d : ℤ) - k - 1) (ActionNerve.nerve a)).W (2 * (d : ℤ) - 1) := by
  unfold nerveComparison
  rw [LinearMap.ker_comp, b.orbitComparison_ker s A a e sm d k hk p he hp]
  exact MHSCat.iso_comap_weight (ActionNerve.quotientIso s _ a) _

/-- The same comparison identifies the top weight with orbit homology. -/
def nerveTopWeightEquiv :
    Filtered.Graded (simplicialMHS s (2 * (d : ℤ) - k - 1)
      (ActionNerve.nerve a)).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (b.orbitComplex (Sp.pt s)).chains k hk :=
  ((MHSCat.grWeight (2 * (d : ℤ)) ⋙ MHSCat.forget).mapIso
    (ActionNerve.quotientIso s (2 * (d : ℤ) - k - 1) a)).toLinearEquiv.trans
    (b.orbitTopWeightEquiv s A a e sm d k hk p he hp)

end Boundary.ClosedFamily.LabelAction

end StackMHS
