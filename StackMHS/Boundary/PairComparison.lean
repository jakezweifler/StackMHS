module

public import StackMHS.Boundary.Pair
public import StackMHS.Boundary.Reduction
public import StackMHS.Betti.Point.Sub

/-!
# The boundary comparison for a smooth closed pair

For a closed immersion of smooth quasi-projective schemes D ↪ X, take
U = X ∖ D with its actual scheme structure. Use the cohomology of U and
the relative cohomology of (X,D), both with their geometric mixed Hodge
structures. A perfect Tate-valued pairing in complementary degrees then
gives the comparison with reduced homology of the augmented diagram of
components of D over those of X.

For a smooth connected projective compactification with a smooth divisor,
the augmentation is the usual one and the vertices are its boundary
components. The proof takes the perfect filtered pairing as input. It
does not assume a weight-zero comparison or spectral sequence data.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Boundary.SmoothPair

open StackMHS.Betti
open scoped StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) {D X : SchFT K} (u : D ⟶ X)

/-- The open complement of the closed immersion in the ambient scheme. -/
def complementOpen [IsClosedImmersion u.hom] : X.X.Opens :=
  ⟨(Set.range u.hom)ᶜ, u.hom.isClosedEmbedding.isClosed_range.isOpen_compl⟩

/-- The separated finite-type scheme U = X ∖ D. -/
def complement [IsClosedImmersion u.hom] : SchFT K := X.openSub (complementOpen u)

/-- The canonical open immersion U → X. -/
abbrev inclusion [IsClosedImmersion u.hom] : complement u ⟶ X := X.openImm (complementOpen u)

theorem inclusion_range [IsClosedImmersion u.hom] :
    Set.range (inclusion u).hom = (Set.range u.hom)ᶜ := by
  exact Scheme.Opens.range_ι (complementOpen u)

variable [Geo.Mixed]

/-- Relative singular cohomology of the actual pair. -/
abbrev relative (i : ℤ) := MHSCat.of (relativeMHS s i u)

/-- Ordinary singular cohomology of the open complement. -/
abbrev ordinary [IsClosedImmersion u.hom] (i : ℤ) :=
  MHSCat.of (singularMHS s i (complement u))

/-- Reindex a weight step by equality of cohomological degrees. -/
def reindex {i j : ℤ} (h : i = j) :
    (relativeMHS s i u).W 0 ≃ₗ[ℚ] (relativeMHS s j u).W 0 := by
  subst j
  exact LinearEquiv.refl _ _

variable [Smooth X.π] [IsQuasiProjective X.π] [Smooth D.π] [IsQuasiProjective D.π]

/-- The reduced comparison in all degrees k ≥ −1. -/
def reducedWeightZeroEquiv (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (branches s u).chains k hk ≃ₗ[ℚ] (relativeMHS s (k + 1) u).W 0 :=
  (weightZeroEquiv s u (augmentedDegree k hk)).trans (reindex s u (augmentedDegree_cast k hk))

section Comparison

variable [IsClosedImmersion u.hom] (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - k - 1) (complement u)).tensor
    (relativeMHS s (k + 1) u)) (MHS.tate (-(d : ℤ))))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

local instance (n : ℕ) : FiniteDimensional ℚ ((branches s u).chains.X n) :=
  finite_chains s u n

/-- The boundary map for a single smooth branch locus. -/
def comparison :
    cohom ℚ ((complement u).pt (Sp.pt s)) (2 * (d : ℤ) - k - 1) →ₗ[ℚ]
      reducedHomology (branches s u).chains k hk :=
  Boundary.comparison _ (ordinary s u) (relative s u) d k hk p (reducedWeightZeroEquiv s u k hk)

theorem comparison_eval (x : cohom ℚ ((complement u).pt (Sp.pt s)) (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology (branches s u).chains k hk) :
    homologyToDual (branches s u).chains (augmentedDegree k hk) (comparison s u d k hk p x) z =
      p (x ⊗ₜ[ℚ] (reducedWeightZeroEquiv s u k hk z : relCohom ℚ (u.an (Sp.pt s)) (k + 1))) :=
  Boundary.comparison_eval _ (ordinary s u) (relative s u) d k hk p
    (reducedWeightZeroEquiv s u k hk) x z

include hp in
/-- A perfect pairing implies surjectivity of the comparison map. -/
theorem comparison_surjective : Function.Surjective (comparison s u d k hk p) :=
  Boundary.comparison_surjective _ (ordinary s u) (relative s u) d k hk p
    (reducedWeightZeroEquiv s u k hk) hp

include hp in
theorem comparison_ker :
    LinearMap.ker (comparison s u d k hk p) =
      (singularMHS s (2 * (d : ℤ) - k - 1) (complement u)).W (2 * (d : ℤ) - 1) :=
  Boundary.comparison_ker _ (ordinary s u) (relative s u) d k hk p
    (reducedWeightZeroEquiv s u k hk) hp

/-- The top graded piece of the actual complement cohomology identifies
with the reduced homology of this boundary. -/
def topWeightEquiv :
    Filtered.Graded (singularMHS s (2 * (d : ℤ) - k - 1) (complement u)).W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology (branches s u).chains k hk :=
  topWeightBoundaryEquiv _ (ordinary s u) (relative s u) d k hk p
    (reducedWeightZeroEquiv s u k hk) hp (nonnegative s u _ _ (by decide))

theorem comparison_factorization :
    (topWeightEquiv s u d k hk p hp).toLinearMap.comp
      ((singularMHS s (2 * (d : ℤ) - k - 1) (complement u)).projectTopWeight (2 * (d : ℤ))
        (MHS.topWeight_bound p hp (nonnegative s u _ _ (by decide)))).toLinearMap =
      comparison s u d k hk p :=
  Boundary.comparison_factorization _ (ordinary s u) (relative s u) d k hk p
    (reducedWeightZeroEquiv s u k hk) hp (nonnegative s u _ _ (by decide))

end Comparison

section Vertices

/-- A degree-zero singular class on D defines a reduced zero-cohomology
class on the discrete boundary. -/
def vertexClass (a : cohom ℚ (D.pt (Sp.pt s)) 0) :
    reducedCohomology (branches s u).chains 0 (by decide) :=
  HomologicalComplex.homologyMap (TopBranches.ofMap (u.an (Sp.pt s))).dualIso.inv 1
    (TopBranches.oneπ _ a)

/-- The weight-zero map is the singular connecting map on component classes. -/
@[simp] theorem reducedWeightZeroEquiv_vertexClass (a : cohom ℚ (D.pt (Sp.pt s)) 0) :
    reducedWeightZeroEquiv s u 0 (by decide) (vertexClass s u a) = delta s u a := by
  let e := (TopBranches.ofMap (u.an (Sp.pt s))).dualIso
  change singularEquiv s u 1 (HomologicalComplex.homologyMap e.hom 1
    (HomologicalComplex.homologyMap e.inv 1 (TopBranches.oneπ _ a))) = _
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp,
    Iso.inv_hom_id, HomologicalComplex.homologyMap_id]
  exact singularEquiv_oneπ s u a

/-- The comparison in degree zero evaluated against any function on
components is the trace pairing against its actual connecting class. -/
theorem comparison_vertexClass [IsClosedImmersion u.hom] (d : ℕ)
    (p : MHS.Hom ((singularMHS s (2 * (d : ℤ) - 0 - 1) (complement u)).tensor
      (relativeMHS s (0 + 1) u)) (MHS.tate (-(d : ℤ))))
    (x : cohom ℚ ((complement u).pt (Sp.pt s)) (2 * (d : ℤ) - 0 - 1))
    (a : cohom ℚ (D.pt (Sp.pt s)) 0) :
    homologyToDual (branches s u).chains 1 (comparison s u d 0 (by decide) p x) (vertexClass s u a) =
      p (x ⊗ₜ[ℚ] δH ℚ (u.an (Sp.pt s)) (show (0 : ℤ) + 1 = 1 by rfl) a) := by
  refine (comparison_eval s u d 0 (by decide) p x (vertexClass s u a)).trans ?_
  rw [reducedWeightZeroEquiv_vertexClass, delta_apply]

end Vertices

end StackMHS.Boundary.SmoothPair
