module

public import StackMHS.Boundary.Reduction
public import StackMHS.Weights.Abutment
public import Mathlib.Algebra.Homology.Embedding.RestrictionHomology

/-!
# The augmented boundary row and weight zero

On the first page of a cohomological first-quadrant spectral sequence,
the differential has bidegree (1,0). Restricting to a fixed row preserves the
incoming and outgoing arrows, including the zero incoming arrow at column zero.
A comparison of augmented boundary cochains with this bottom row therefore
identifies reduced cohomology with weight zero at the shifted degree.

This is conditional on purity, convergence in mixed Hodge structures, a
chain-level comparison with the bottom row and a perfect trace pairing.
The lower weight bound follows from the abutment filtration.
-/

@[expose] public noncomputable section

open Module CategoryTheory

universe u v

namespace StackMHS.Boundary

open Weights

/-- The bidegree of the differential on the first page. -/
abbrev firstPageShape := ComplexShape.spectralSequenceNat (1, 1 - 1)

/-- Embed the qth cochain row into the first page. -/
abbrev rowEmbedding (q : ℕ) : (ComplexShape.up ℕ).Embedding firstPageShape :=
  ComplexShape.Embedding.mk' _ _ (fun n => (n, q)) (fun _ _ h => congrArg Prod.fst h)
    (by
      intro i j
      change i + 1 = j ↔ (i : ℤ) + 1 = j ∧ (q : ℤ) + (1 - 1) = q
      omega)

instance (q : ℕ) : (rowEmbedding q).IsRelIff := .mk' ..

theorem next_in_row (q n : ℕ) :
    firstPageShape.next (n, q) = ((ComplexShape.up ℕ).next n, q) := by
  have h : (ComplexShape.up ℕ).Rel n (n + 1) := rfl
  rw [(ComplexShape.up ℕ).next_eq' h]
  exact firstPageShape.next_eq' ((rowEmbedding q).rel h)

theorem prev_in_row (q n : ℕ) :
    firstPageShape.prev (n, q) = ((ComplexShape.up ℕ).prev n, q) := by
  cases n with
  | zero =>
    rw [firstPageShape.prev_eq_self' (0, q) (by
          intro i hi
          have h : (i.1 : ℤ) + 1 = 0 := hi.1
          omega),
        (ComplexShape.up ℕ).prev_eq_self' 0 (fun i => Nat.succ_ne_zero i)]
  | succ n =>
    have h : (ComplexShape.up ℕ).Rel n (n + 1) := rfl
    rw [(ComplexShape.up ℕ).prev_eq' h]
    exact firstPageShape.prev_eq' ((rowEmbedding q).rel h)

section Rows

variable (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1)

/-- The rational complex underlying the first page. -/
abbrev rationalFirstPage : HomologicalComplex (ModuleCat.{u} ℚ) firstPageShape :=
  (MHSCat.forget.mapHomologicalComplex _).obj (E.page 1)

/-- The genuine qth cochain row, with its given first differential. -/
abbrev rationalRow (q : ℕ) : CochainComplex (ModuleCat.{u} ℚ) ℕ :=
  (rationalFirstPage E).restriction (rowEmbedding q)

/-- Row cohomology agrees with homology of the total first-page diagram at (n,q). -/
def rowHomologyIso (q n : ℕ) :
    (rationalRow E q).homology n ≅ (rationalFirstPage E).homology (n, q) :=
  (rationalFirstPage E).restrictionHomologyIso (rowEmbedding q)
    ((ComplexShape.up ℕ).prev n) n ((ComplexShape.up ℕ).next n) rfl rfl
    rfl rfl rfl (prev_in_row q n) (next_in_row q n)

/-- Pointwise identifications commuting with the first differential suffice to
construct the required cochain isomorphism. -/
def rowIsoOfEquiv (q : ℕ) (K : CochainComplex (ModuleCat.{u} ℚ) ℕ)
    (e : ∀ n, K.X n ≃ₗ[ℚ] (rationalFirstPage E).X (n, q))
    (comm : ∀ n x, e (n + 1) (K.d n (n + 1) x) =
      (rationalFirstPage E).d (n, q) (n + 1, q) (e n x)) : K ≅ rationalRow E q :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (e n).toModuleIso) (by
    intro n m h
    change n + 1 = m at h
    subst m
    exact ModuleCat.hom_ext (LinearMap.ext fun x => (comm n x).symm))

end Rows

section WeightZero

variable {C : ChainComplex (ModuleCat.{u} ℚ) ℕ}
  {E : CohomologicalSpectralSequenceNat MHSCat.{u} 1} {n : ℕ} {X : MHSCat.{u}}

/-- A comparison of augmented cochains with the rational bottom row forces
degreewise finiteness of the chains. -/
theorem finiteDimensional_of_rowIso (e : dualComplex C ≅ rationalRow E 0) (i : ℕ) :
    FiniteDimensional ℚ (C.X i) := by
  apply (Module.finite_dual_iff ℚ).mp
  let u := (HomologicalComplex.Hom.isoApp e i).toLinearEquiv
  let : FiniteDimensional ℚ ((rationalRow E 0).X i) := ((E.page 1).X (i, 0)).finite
  exact FiniteDimensional.of_injective u.toLinearMap u.injective

/-- A chain-level identification with the bottom row gives the actual W₀ of
the abutment. The first arrow is induced by the cochain isomorphism. -/
def cohomologyWeightZeroIso (A : Abutment E n X) (h : PureRows E)
    (e : dualComplex C ≅ rationalRow E 0) :
    (dualComplex C).homology n ≅ ModuleCat.of ℚ (X.str.W 0) :=
  HomologicalComplex.homologyMapIso e n ≪≫ rowHomologyIso E 0 n ≪≫ A.rationalWeightZeroIso h

/-- The rational linear equivalence obtained from the chain comparison. -/
def cohomologyWeightZeroEquiv (A : Abutment E n X) (h : PureRows E)
    (e : dualComplex C ≅ rationalRow E 0) :
    (dualComplex C).homology n ≃ₗ[ℚ] X.str.W 0 :=
  (cohomologyWeightZeroIso A h e).toLinearEquiv

end WeightZero

section SpectralComparison

variable (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)
  (H : ℤ → MHSCat.{v}) (Hc : ℤ → MHSCat.{u}) (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor (Hc (k + 1)).str)
    (MHS.tate (-(d : ℤ))))
  {E : CohomologicalSpectralSequenceNat MHSCat.{u} 1}
  (A : Abutment E (augmentedDegree k hk) (Hc (k + 1)))
  (h : PureRows E) (e : dualComplex C ≅ rationalRow E 0)

/-- Comparison defined from the bottom row of the first page, with convergence
in total degree k + 1. Neither finiteness of chains nor the comparison on
cohomology needs to be supplied separately. -/
def spectralComparison :
    H (2 * (d : ℤ) - k - 1) →ₗ[ℚ] reducedHomology C k hk := by
  let := finiteDimensional_of_rowIso e (augmentedDegree k hk)
  exact comparison C H Hc d k hk p (cohomologyWeightZeroEquiv A h e)

theorem spectralComparison_eval (x : H (2 * (d : ℤ) - k - 1))
    (z : reducedCohomology C k hk) :
    homologyToDual C (augmentedDegree k hk) (spectralComparison C H Hc d k hk p A h e x) z =
      p (x ⊗ₜ[ℚ] (cohomologyWeightZeroEquiv A h e z : Hc (k + 1))) := by
  let := finiteDimensional_of_rowIso e (augmentedDegree k hk)
  exact comparison_eval C H Hc d k hk p (cohomologyWeightZeroEquiv A h e) x z

variable (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

include hp in
/-- The boundary surjection from a pure-row spectral sequence, a cochain
comparison and a perfect compatible pairing. -/
theorem spectralComparison_surjective :
    Function.Surjective (spectralComparison C H Hc d k hk p A h e) := by
  let := finiteDimensional_of_rowIso e (augmentedDegree k hk)
  exact comparison_surjective C H Hc d k hk p (cohomologyWeightZeroEquiv A h e) hp

include hp in
theorem spectralComparison_ker :
    LinearMap.ker (spectralComparison C H Hc d k hk p A h e) =
      (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ) - 1) := by
  let := finiteDimensional_of_rowIso e (augmentedDegree k hk)
  exact comparison_ker C H Hc d k hk p (cohomologyWeightZeroEquiv A h e) hp

include A h hp in
/-- The lower weight bound for Hc, and hence the upper bound for H, follow
from purity and convergence in the first quadrant. -/
theorem spectralComparison_top :
    (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ)) = ⊤ :=
  MHS.topWeight_bound p hp (A.weight_zero_below h (-1) (by decide))

/-- The top weight identification with reduced boundary homology.
The first quadrant supplies the vanishing of negative weights of Hc. -/
def spectralTopWeightEquiv :
    Filtered.Graded (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology C k hk := by
  let := finiteDimensional_of_rowIso e (augmentedDegree k hk)
  exact topWeightBoundaryEquiv C H Hc d k hk p (cohomologyWeightZeroEquiv A h e)
    hp (A.weight_zero_below h (-1) (by decide))

theorem spectralComparison_factorization :
    (spectralTopWeightEquiv C H Hc d k hk p A h e hp).toLinearMap.comp
      ((H (2 * (d : ℤ) - k - 1)).str.projectTopWeight (2 * (d : ℤ))
        (spectralComparison_top H Hc d k hk p A h hp)).toLinearMap =
      spectralComparison C H Hc d k hk p A h e := by
  let := finiteDimensional_of_rowIso e (augmentedDegree k hk)
  exact comparison_factorization C H Hc d k hk p (cohomologyWeightZeroEquiv A h e)
    hp (A.weight_zero_below h (-1) (by decide))

end SpectralComparison

section Naturality

open HomologicalComplex

variable {E E' : CohomologicalSpectralSequenceNat MHSCat.{u} 1}

/-- The underlying rational comparison on first pages. -/
abbrev firstPageMap (φ : E ⟶ E') : rationalFirstPage E ⟶ rationalFirstPage E' :=
  (MHSCat.forget.mapHomologicalComplex _).map (φ.hom 1)

/-- The induced comparison on cochains in row q. -/
abbrev rowMap (φ : E ⟶ E') (q : ℕ) : rationalRow E q ⟶ rationalRow E' q :=
  restrictionMap (firstPageMap φ) (rowEmbedding q)

/-- Cycles of the row map canonically to cycles on the page. -/
def rowCyclesIso (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) (q n : ℕ) :
    (rationalRow E q).cycles n ≅ (rationalFirstPage E).cycles (n, q) :=
  (rationalFirstPage E).restrictionCyclesIso (rowEmbedding q) n
    ((ComplexShape.up ℕ).next n) rfl rfl rfl (next_in_row q n)

variable (φ : E ⟶ E') (q n : ℕ)

@[reassoc]
theorem rowCyclesIso_i (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) :
    (rowCyclesIso E q n).hom ≫ (rationalFirstPage E).iCycles (n, q) =
      (rationalRow E q).iCycles n := by
  exact ((rationalFirstPage E).restrictionCyclesIso_hom_iCycles (rowEmbedding q)
    n ((ComplexShape.up ℕ).next n) rfl rfl rfl (next_in_row q n)).trans (Category.comp_id _)

@[reassoc]
theorem π_rowHomologyIso (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) :
    (rationalRow E q).homologyπ n ≫ (rowHomologyIso E q n).hom =
      (rowCyclesIso E q n).hom ≫ (rationalFirstPage E).homologyπ (n, q) := by
  rw [rowHomologyIso, homologyπ_restrictionHomologyIso_hom]
  rfl

@[reassoc]
theorem rowCyclesIso_naturality :
    cyclesMap (rowMap φ q) n ≫ (rowCyclesIso E' q n).hom =
      (rowCyclesIso E q n).hom ≫ cyclesMap (firstPageMap φ) (n, q) := by
  rw [← cancel_mono ((rationalFirstPage E').iCycles (n, q)), Category.assoc, rowCyclesIso_i,
    cyclesMap_i, Category.assoc, cyclesMap_i, rowCyclesIso_i_assoc]
  rfl

@[reassoc]
theorem rowHomologyIso_naturality :
    homologyMap (rowMap φ q) n ≫ (rowHomologyIso E' q n).hom =
      (rowHomologyIso E q n).hom ≫ homologyMap (firstPageMap φ) (n, q) := by
  rw [← cancel_epi ((rationalRow E q).homologyπ n), homologyπ_naturality_assoc,
    π_rowHomologyIso, π_rowHomologyIso_assoc, homologyπ_naturality,
    rowCyclesIso_naturality_assoc]

end Naturality

section CohomologyNaturality

open HomologicalComplex

variable {C C' : ChainComplex (ModuleCat.{u} ℚ) ℕ}
  {E E' : CohomologicalSpectralSequenceNat MHSCat.{u} 1}
  {X X' : MHSCat.{u}} {n : ℕ} {A : Abutment E n X} {B : Abutment E' n X'}
  (f : C' ⟶ C) (φ : A.Hom B) (h : PureRows E) (h' : PureRows E')
  (e : dualComplex C ≅ rationalRow E 0) (e' : dualComplex C' ≅ rationalRow E' 0)
  (comm : dualComplexMap f ≫ e'.hom = e.hom ≫ rowMap φ.pages 0)

include comm

/-- A comparison of spectral sequences respecting the cochain identifications
induces the corresponding comparison on weight zero. -/
@[reassoc]
theorem cohomologyWeightZeroIso_naturality :
    homologyMap (dualComplexMap f) n ≫ (cohomologyWeightZeroIso B h' e').hom =
      (cohomologyWeightZeroIso A h e).hom ≫
        ModuleCat.ofHom ((MHSCat.hom φ.abutment.hom).weightMap 0) := by
  simp only [cohomologyWeightZeroIso, Iso.trans_hom, homologyMapIso_hom, Category.assoc]
  rw [← homologyMap_comp_assoc, comm, homologyMap_comp_assoc,
    rowHomologyIso_naturality_assoc, A.rationalWeightZeroIso_naturality B φ h h']

theorem cohomologyWeightZeroEquiv_naturality (z : (dualComplex C).homology n) :
    cohomologyWeightZeroEquiv B h' e' (homologyMap (dualComplexMap f) n z) =
      (MHSCat.hom φ.abutment.hom).weightMap 0 (cohomologyWeightZeroEquiv A h e z) :=
  congrArg (fun g => g z) (cohomologyWeightZeroIso_naturality f φ h h' e e' comm)

end CohomologyNaturality

section ComparisonNaturality

variable {C C' : ChainComplex (ModuleCat.{u} ℚ) ℕ}
  {H H' : ℤ → MHSCat.{v}} {Hc Hc' : ℤ → MHSCat.{u}}
  {E E' : CohomologicalSpectralSequenceNat MHSCat.{u} 1}
  (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor (Hc (k + 1)).str) (MHS.tate (-(d : ℤ))))
  (p' : MHS.Hom ((H' (2 * (d : ℤ) - k - 1)).str.tensor (Hc' (k + 1)).str) (MHS.tate (-(d : ℤ))))
  {A : Abutment E (augmentedDegree k hk) (Hc (k + 1))}
  {B : Abutment E' (augmentedDegree k hk) (Hc' (k + 1))}
  (h : PureRows E) (h' : PureRows E')
  (e : dualComplex C ≅ rationalRow E 0) (e' : dualComplex C' ≅ rationalRow E' 0)

/-- Naturality requires a compatible chain map, a map of convergent spectral
sequences and adjointness for the trace pairings. Perfection is only needed
to deduce surjectivity of the two maps. -/
theorem spectralComparison_naturality (f : C' ⟶ C) (φ : A.Hom B)
    (g : H' (2 * (d : ℤ) - k - 1) →ₗ[ℚ] H (2 * (d : ℤ) - k - 1))
    (comm : dualComplexMap f ≫ e'.hom = e.hom ≫ rowMap φ.pages 0)
    (adj : ∀ x y, p (g x ⊗ₜ[ℚ] y) = p' (x ⊗ₜ[ℚ] MHSCat.hom φ.abutment.hom y)) :
    (HomologicalComplex.homologyMap f (augmentedDegree k hk)).hom.comp
      (spectralComparison C' H' Hc' d k hk p' B h' e') =
    (spectralComparison C H Hc d k hk p A h e).comp g := by
  let := finiteDimensional_of_rowIso e (augmentedDegree k hk)
  apply LinearMap.ext
  intro x
  apply (homologyDualEquiv C (augmentedDegree k hk)).injective
  apply LinearMap.ext
  intro z
  change homologyToDual C _ (HomologicalComplex.homologyMap f _
      (spectralComparison C' H' Hc' d k hk p' B h' e' x)) z =
    homologyToDual C _ (spectralComparison C H Hc d k hk p A h e (g x)) z
  rw [homologyToDual_natural_apply, spectralComparison_eval, spectralComparison_eval,
    cohomologyWeightZeroEquiv_naturality f φ h h' e e' comm]
  exact (adj x _).symm

end ComparisonNaturality

end StackMHS.Boundary
