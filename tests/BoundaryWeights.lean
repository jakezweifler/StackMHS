import StackMHS.Boundary.WeightZero

/-! Check the spectral comparison and its chain-level inputs. -/

open Module CategoryTheory StackMHS StackMHS.Boundary StackMHS.Weights

#check @rowIsoOfEquiv
#check @cohomologyWeightZeroEquiv
#check @cohomologyWeightZeroEquiv_naturality
#check @spectralComparison_surjective
#check @spectralComparison_ker
#check @spectralTopWeightEquiv
#check @spectralComparison_factorization
#check @spectralComparison_naturality
#print axioms Boundary.rowIsoOfEquiv
#print axioms Boundary.rowHomologyIso
#print axioms Boundary.rowHomologyIso_naturality
#print axioms Boundary.finiteDimensional_of_rowIso
#print axioms Boundary.cohomologyWeightZeroEquiv
#print axioms Boundary.cohomologyWeightZeroEquiv_naturality
#print axioms Boundary.spectralComparison_eval
#print axioms Boundary.spectralComparison_surjective
#print axioms Boundary.spectralComparison_ker
#print axioms Boundary.spectralComparison_top
#print axioms Boundary.spectralTopWeightEquiv
#print axioms Boundary.spectralComparison_factorization
#print axioms Boundary.spectralComparison_naturality

/-- The augmentation is in column zero, with no incoming arrow. -/
example : firstPageShape.prev (0, 0) = (0, 0) :=
  firstPageShape.prev_eq_self' (0, 0) (by
    intro p h
    have : (p.1 : ℤ) + 1 = 0 := h.1
    omega)

example : firstPageShape.next (0, 0) = (1, 0) := firstPageShape.next_eq' (by simp [firstPageShape])
example : firstPageShape.next (3, 2) = (4, 2) := firstPageShape.next_eq' (by simp [firstPageShape])

universe u v

namespace TestRowComparison

variable (C : ChainComplex (ModuleCat.{u} ℚ) ℕ)
  (H : ℤ → MHSCat.{v}) (Hc : ℤ → MHSCat.{u})
  (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) (h : PureRows E)
  (e : ∀ n, Dual ℚ (C.X n) ≃ₗ[ℚ] ((E.page 1).X (n, 0)))
  (comm : ∀ n z, e (n + 1) ((C.d (n + 1) n).hom.dualMap z) =
    MHSCat.hom ((E.page 1).d (n, 0) (n + 1, 0)) (e n z))

include comm in
/-- The input is only a comparison of the individual cochains and the
first differential. No comparison on cohomology is supplied. -/
example (A : Abutment E 0 (Hc 0)) :
    Nonempty (reducedCohomology C (-1) (by decide) ≃ₗ[ℚ] (Hc 0).str.W 0) := by
  let u := rowIsoOfEquiv E 0 (dualComplex C) e comm
  exact ⟨cohomologyWeightZeroEquiv A h u⟩

include comm h in
/-- Recover the surjection and precise kernel solely from pointwise
comparisons, purity, convergence and the perfect pairing. -/
theorem fromDifferentials (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
    (A : Abutment E (augmentedDegree k hk) (Hc (k + 1)))
    (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor (Hc (k + 1)).str)
      (MHS.tate (-(d : ℤ))))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    ∃ f : H (2 * (d : ℤ) - k - 1) →ₗ[ℚ] reducedHomology C k hk,
      Function.Surjective f ∧ LinearMap.ker f =
        (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ) - 1) := by
  let u := rowIsoOfEquiv E 0 (dualComplex C) e comm
  exact ⟨_, spectralComparison_surjective C H Hc d k hk p A h u hp,
    spectralComparison_ker C H Hc d k hk p A h u hp⟩

#check @fromDifferentials
#print axioms fromDifferentials

end TestRowComparison
