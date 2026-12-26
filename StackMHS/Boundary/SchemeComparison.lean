module

public import StackMHS.Boundary.GeometricRow
public import StackMHS.Boundary.WeightZero

/-!
# Boundary comparison for a first page given by smooth projective schemes

Suppose the entries of a first-quadrant cohomological spectral sequence in
mixed Hodge structures are identified with the alternating parts of the
cohomology of smooth projective schemes of ordered branches. The actual
geometric purity theorem supplies purity of the rows. Identification of the
first differential in row zero with the signed sum of pullbacks then gives
the comparison with the dual of the signed cellular chains.

The construction of this spectral sequence, its convergence to cohomology
with compact supports, the first-page identifications, and the perfect
geometric trace pairing remain separate requirements. They are explicit
in the final comparison statements. This does not assert that a compactified
stack has such a diagram of schemes.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

universe v

namespace StackMHS.Boundary.SFTBranches

open Weights

variable {K : Type} [Field K] [Geo.Mixed] (X : SFTBranches (Sp K)) (s : K →+* ℂ)
  {E : CohomologicalSpectralSequenceNat MHSCat.{0} 1}

/-- Put the actual signed Betti complex in a row of the first page, given
termwise isomorphisms in MHS and compatibility of the first differential. -/
def firstPageRowIso (q : ℕ)
    (e : ∀ n, (E.page 1).X (n, q) ≅ (X.geometricRow s q).term n)
    (comm : ∀ n, (E.page 1).d (n, q) (n + 1, q) =
      (e n).hom ≫ (X.geometricRow s q).cochains.d n (n + 1) ≫ (e (n + 1)).inv) :
    (MHSCat.forget.mapHomologicalComplex _).obj (X.geometricRow s q).cochains ≅
      rationalRow E q :=
  HomologicalComplex.Hom.isoOfComponents (fun n => MHSCat.forget.mapIso (e n).symm) (by
    intro n m h
    change n + 1 = m at h
    subst m
    change MHSCat.forget.map (e n).inv ≫ MHSCat.forget.map ((E.page 1).d (n, q) (n + 1, q)) =
      MHSCat.forget.map ((X.geometricRow s q).cochains.d n (n + 1)) ≫
        MHSCat.forget.map (e (n + 1)).inv
    rw [← Functor.map_comp, comm, Iso.inv_hom_id_assoc, Functor.map_comp])

/-- A comparison in degree zero of the scheme cohomology gives the desired
cochain isomorphism without assuming a comparison on path components or
on homology. -/
def firstPageDualIso (e : ∀ n, (E.page 1).X (n, 0) ≅ (X.geometricRow s 0).term n)
    (comm : ∀ n, (E.page 1).d (n, 0) (n + 1, 0) =
      (e n).hom ≫ (X.geometricRow s 0).cochains.d n (n + 1) ≫ (e (n + 1)).inv) :
    dualComplex (X.an (Sp.pt s)).components.chains ≅ rationalRow E 0 :=
  X.geometricDualIso s ≪≫ X.firstPageRowIso s 0 e comm

/-- Degree-zero identification already suffices to show the associated
first-page row is pure, without smoothness or projectivity assumptions. -/
theorem bottom_pure (e : ∀ n, (E.page 1).X (n, 0) ≅ (X.geometricRow s 0).term n) (n : ℕ) :
    ((E.page 1).X (n, 0)).str.IsPure 0 :=
  MHSCat.isPure_of_iso (e n).symm (X.geometric_zero_pure s n)

variable [∀ n, Smooth (X.level n).π] [∀ n, IsProjective (X.level n).π]
  (e : ∀ n q : ℕ, (E.page 1).X (n, q) ≅ (X.geometricRow s q).term n)

include X s e in
/-- Smooth projective purity determines the weights of the whole first page. -/
theorem pureRows : PureRows E := by
  rintro ⟨n, q⟩
  exact MHSCat.isPure_of_iso (e n q).symm (X.geometric_term_pure s q)

include X s e in
/-- These first-page identifications imply degeneration without any
hypothesis on the first differential. -/
theorem degenerates : DegeneratesAt E 2 :=
  firstQuadrant_degeneration E (X.pureRows s e)

variable (comm : ∀ n, (E.page 1).d (n, 0) (n + 1, 0) =
  (e n 0).hom ≫ (X.geometricRow s 0).cochains.d n (n + 1) ≫ (e (n + 1) 0).inv)

/-- Evaluate cohomology of the dual of the augmented boundary complex
as the actual weight-zero subspace of the abutment. -/
def weightZeroEquiv {n : ℕ} {Y : MHSCat.{0}} (A : Abutment E n Y) :
    (dualComplex (X.an (Sp.pt s)).components.chains).homology n ≃ₗ[ℚ] Y.str.W 0 :=
  cohomologyWeightZeroEquiv A (X.pureRows s e) (X.firstPageDualIso s (fun n => e n 0) comm)

section Comparison

variable (H : ℤ → MHSCat.{v}) (Hc : ℤ → MHSCat.{0}) (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor (Hc (k + 1)).str)
    (MHS.tate (-(d : ℤ))))
  (A : Abutment E (augmentedDegree k hk) (Hc (k + 1)))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- Conditional comparison using the ordered schemes and first-page isomorphisms. -/
def comparison :
    H (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (X.an (Sp.pt s)).components.chains k hk :=
  spectralComparison _ H Hc d k hk p A (X.pureRows s e)
    (X.firstPageDualIso s (fun n => e n 0) comm)

theorem comparison_eval (x : H (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology (X.an (Sp.pt s)).components.chains k hk) :
    homologyToDual (X.an (Sp.pt s)).components.chains (augmentedDegree k hk)
        (X.comparison s e comm H Hc d k hk p A x) z =
      p (x ⊗ₜ[ℚ] (X.weightZeroEquiv s e comm A z : Hc (k + 1))) :=
  spectralComparison_eval _ H Hc d k hk p A (X.pureRows s e)
    (X.firstPageDualIso s (fun n => e n 0) comm) x z

include hp in
/-- The geometric inputs imply the surjection in reduced degree k. -/
theorem comparison_surjective :
    Function.Surjective (X.comparison s e comm H Hc d k hk p A) :=
  spectralComparison_surjective _ H Hc d k hk p A (X.pureRows s e)
    (X.firstPageDualIso s (fun n => e n 0) comm) hp

include hp in
theorem comparison_ker :
    LinearMap.ker (X.comparison s e comm H Hc d k hk p A) =
      (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ) - 1) :=
  spectralComparison_ker _ H Hc d k hk p A (X.pureRows s e)
    (X.firstPageDualIso s (fun n => e n 0) comm) hp

/-- In fact the top graded piece is identified with reduced boundary homology. -/
def topWeightEquiv :
    Filtered.Graded (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (X.an (Sp.pt s)).components.chains k hk :=
  spectralTopWeightEquiv _ H Hc d k hk p A (X.pureRows s e)
    (X.firstPageDualIso s (fun n => e n 0) comm) hp

theorem comparison_factorization :
    (X.topWeightEquiv s e comm H Hc d k hk p A hp).toLinearMap.comp
      ((H (2 * (d : ℤ) - k - 1)).str.projectTopWeight (2 * (d : ℤ))
        (spectralComparison_top H Hc d k hk p A (X.pureRows s e) hp)).toLinearMap =
      X.comparison s e comm H Hc d k hk p A :=
  spectralComparison_factorization _ H Hc d k hk p A (X.pureRows s e)
    (X.firstPageDualIso s (fun n => e n 0) comm) hp

end Comparison

end StackMHS.Boundary.SFTBranches
