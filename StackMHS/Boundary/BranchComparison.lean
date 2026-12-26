module

public import StackMHS.Boundary.Chains
public import StackMHS.Boundary.WeightZero

/-!
# Comparison using alternating functions on ordered branches

Use an actual symmetric Δ-complex with augmented signed coinvariant chains.
A comparison of the first row with alternating functions on ordered cells
suffices as input. Its compatibility with the signed face sum is a cochain
condition. The first-quadrant purity and abutment results then recover the
weight-zero identification. No freeness assumption on the action on cells
is needed.

The construction of a geometric spectral sequence, its convergence, its
comparison on individual cochains, and a compatible perfect trace pairing
are independent obligations.
-/

@[expose] public noncomputable section

open Module CategoryTheory

universe u v

namespace StackMHS.Boundary.Branches

open Weights

variable (B : Branches.{u})
  {E : CohomologicalSpectralSequenceNat MHSCat.{u} 1}

/-- Degreewise identifications of the alternating functions with the bottom
row, compatible with the alternating sum of face pullbacks, give a cochain
isomorphism. -/
def alternatingRowIso
    (e : ∀ n, B.alternating n ≃ₗ[ℚ] ((E.page 1).X (n, 0)))
    (comm : ∀ n a, e (n + 1) (B.coboundary n a) =
      MHSCat.hom ((E.page 1).d (n, 0) (n + 1, 0)) (e n a)) :
    B.cochains ≅ rationalRow E 0 :=
  rowIsoOfEquiv E 0 B.cochains e (fun n a => by
    rw [B.cochains_d]
    exact comm n a)

/-- The bottom-row comparison on cochains gives the exact weight-zero subspace. -/
def alternatingWeightZeroEquiv {n : ℕ} {X : MHSCat.{u}} (A : Abutment E n X)
    (h : PureRows E) (e : B.cochains ≅ rationalRow E 0) :
    B.cochains.homology n ≃ₗ[ℚ] X.str.W 0 :=
  (HomologicalComplex.homologyMapIso e n ≪≫ rowHomologyIso E 0 n ≪≫
    A.rationalWeightZeroIso h).toLinearEquiv

/-- Under generator evaluation, the two weight-zero identifications agree. -/
theorem alternatingWeightZeroEquiv_apply {n : ℕ} {X : MHSCat.{u}} (A : Abutment E n X)
    (h : PureRows E) (e : B.cochains ≅ rationalRow E 0)
    (z : (dualComplex B.chains).homology n) :
    B.alternatingWeightZeroEquiv A h e (HomologicalComplex.homologyMap B.dualIso.hom n z) =
      cohomologyWeightZeroEquiv A h (B.dualIso ≪≫ e) z := by
  change (A.rationalWeightZeroIso h).hom ((rowHomologyIso E 0 n).hom
    (HomologicalComplex.homologyMap e.hom n (HomologicalComplex.homologyMap B.dualIso.hom n z))) =
    (A.rationalWeightZeroIso h).hom ((rowHomologyIso E 0 n).hom
      (HomologicalComplex.homologyMap (B.dualIso.hom ≫ e.hom) n z))
  rw [HomologicalComplex.homologyMap_comp]
  rfl

section Comparison

variable (H : ℤ → MHSCat.{v}) (Hc : ℤ → MHSCat.{u}) (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor (Hc (k + 1)).str)
    (MHS.tate (-(d : ℤ))))
  (A : Abutment E (augmentedDegree k hk) (Hc (k + 1)))
  (h : PureRows E) (e : B.cochains ≅ rationalRow E 0)

/-- Map from ordinary cohomology to the reduced signed boundary chains modulo boundaries. -/
def toReducedHomology :
    H (2 * (d : ℤ) - k - 1) →ₗ[ℚ] reducedHomology B.chains k hk :=
  spectralComparison B.chains H Hc d k hk p A h (B.dualIso ≪≫ e)

/-- Evaluate the image against an alternating cohomology class. -/
theorem toReducedHomology_eval (x : H (2 * (d : ℤ) - k - 1))
    (z : B.cochains.homology (augmentedDegree k hk)) :
    homologyToDual B.chains (augmentedDegree k hk)
        (B.toReducedHomology H Hc d k hk p A h e x)
        (HomologicalComplex.homologyMap B.dualIso.inv _ z) =
      p (x ⊗ₜ[ℚ] (B.alternatingWeightZeroEquiv A h e z : Hc (k + 1))) := by
  rw [toReducedHomology, spectralComparison_eval, ← alternatingWeightZeroEquiv_apply,
    ← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id,
    HomologicalComplex.homologyMap_id]
  rfl

variable (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

include hp in
theorem toReducedHomology_surjective :
    Function.Surjective (B.toReducedHomology H Hc d k hk p A h e) :=
  spectralComparison_surjective B.chains H Hc d k hk p A h (B.dualIso ≪≫ e) hp

include hp in
theorem toReducedHomology_ker :
    LinearMap.ker (B.toReducedHomology H Hc d k hk p A h e) =
      (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ) - 1) :=
  spectralComparison_ker B.chains H Hc d k hk p A h (B.dualIso ≪≫ e) hp

/-- The top weight piece identifies with reduced homology of the signed chain complex. -/
def topWeightEquiv :
    Filtered.Graded (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology B.chains k hk :=
  spectralTopWeightEquiv B.chains H Hc d k hk p A h (B.dualIso ≪≫ e) hp

theorem toReducedHomology_factorization :
    (B.topWeightEquiv H Hc d k hk p A h e hp).toLinearMap.comp
      ((H (2 * (d : ℤ) - k - 1)).str.projectTopWeight (2 * (d : ℤ))
        (spectralComparison_top H Hc d k hk p A h hp)).toLinearMap =
      B.toReducedHomology H Hc d k hk p A h e :=
  spectralComparison_factorization B.chains H Hc d k hk p A h (B.dualIso ≪≫ e) hp

end Comparison

/-- A commuting square of alternating cochains supplies the corresponding
square on dual chains used in `spectralComparison_naturality`. -/
theorem Hom.dualRow_comm {B D : Branches.{u}}
    {E' : CohomologicalSpectralSequenceNat MHSCat.{u} 1}
    (f : Hom D B) (φ : E ⟶ E') (e : B.cochains ≅ rationalRow E 0)
    (e' : D.cochains ≅ rationalRow E' 0)
    (comm : f.cochainsMap ≫ e'.hom = e.hom ≫ rowMap φ 0) :
    dualComplexMap f.chainsMap ≫ (D.dualIso ≪≫ e').hom =
      (B.dualIso ≪≫ e).hom ≫ rowMap φ 0 := by
  rw [Iso.trans_hom, Iso.trans_hom, Hom.dualIso_naturality_assoc, comm, Category.assoc]

section EmptyDegree

variable [Unique (B.Cell 0)] {X : MHSCat.{v}} {Y : MHSCat.{u}} (d : ℕ)
  (p : MHS.Hom (X.str.tensor Y.str) (MHS.tate (-(d : ℤ))))
  (A : Abutment E 0 Y) (h : PureRows E) (e : B.cochains ≅ rationalRow E 0)
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- In reduced degree −1, an empty boundary gives the rational line at the
top weight. Here X and Y are the ordinary degree 2d and compact degree 0 inputs. -/
def emptyBoundaryTopWeight [IsEmpty (B.Cell 1)] :
    Filtered.Graded X.str.W (2 * (d : ℤ)) ≃ₗ[ℚ] ℚ :=
  (B.topWeightEquiv (fun _ => X) (fun _ => Y) d (-1) le_rfl p A h e hp).trans
    B.emptyHomologyEquiv

include A h e hp in
/-- A nonempty boundary with a single augmentation removes that top piece. -/
theorem weightBelowTop_of_vertex [Nonempty (B.Cell 1)] :
    X.str.W (2 * (d : ℤ) - 1) = ⊤ := by
  rw [← B.toReducedHomology_ker (fun _ => X) (fun _ => Y) d (-1) le_rfl p A h e hp]
  exact top_unique fun _ _ => B.homology_zero_of_vertex _

end EmptyDegree

end StackMHS.Boundary.Branches
