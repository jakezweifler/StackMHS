import StackMHS.Boundary.BranchComparison

/-! Bottom-row inputs on signed cochains, including the augmented degree. -/

open CategoryTheory StackMHS StackMHS.Boundary StackMHS.Weights

#check @Branches.alternatingRowIso
#check @Branches.alternatingWeightZeroEquiv
#check @Branches.toReducedHomology_eval
#check @Branches.toReducedHomology_surjective
#check @Branches.toReducedHomology_ker
#check @Branches.topWeightEquiv
#check @Branches.Hom.dualRow_comm
#check @Branches.emptyBoundaryTopWeight
#check @Branches.weightBelowTop_of_vertex
#print axioms Branches.alternatingRowIso
#print axioms Branches.alternatingWeightZeroEquiv_apply
#print axioms Branches.toReducedHomology_eval
#print axioms Branches.toReducedHomology_surjective
#print axioms Branches.toReducedHomology_ker
#print axioms Branches.topWeightEquiv
#print axioms Branches.toReducedHomology_factorization
#print axioms Branches.Hom.dualRow_comm
#print axioms Branches.emptyBoundaryTopWeight
#print axioms Branches.weightBelowTop_of_vertex

noncomputable section

universe u v

namespace SignedRow

variable (B : Branches.{u}) (H : ℤ → MHSCat.{v}) (Hc : ℤ → MHSCat.{u})
  (E : CohomologicalSpectralSequenceNat MHSCat.{u} 1) (h : PureRows E)
  (e : ∀ n, B.alternating n ≃ₗ[ℚ] ((E.page 1).X (n, 0)))
  (comm : ∀ n a, e (n + 1) (B.coboundary n a) =
    MHSCat.hom ((E.page 1).d (n, 0) (n + 1, 0)) (e n a))

include comm h in
/-- The action may have stabilizers. Only the signed cochains are inputs. -/
theorem fromSignedDifferentials (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
    (A : Abutment E (augmentedDegree k hk) (Hc (k + 1)))
    (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor (Hc (k + 1)).str)
      (MHS.tate (-(d : ℤ))))
    (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair) :
    ∃ f : H (2 * (d : ℤ) - k - 1) →ₗ[ℚ] reducedHomology B.chains k hk,
      Function.Surjective f ∧ LinearMap.ker f =
        (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ) - 1) := by
  let u := B.alternatingRowIso e comm
  exact ⟨_, B.toReducedHomology_surjective H Hc d k hk p A h u hp,
    B.toReducedHomology_ker H Hc d k hk p A h u hp⟩

#check @fromSignedDifferentials
#print axioms fromSignedDifferentials

end SignedRow

namespace AugmentedDegree

open Branches

abbrev empty := ofComplex (⊥ : AbstractSimplicialComplex Empty)
abbrev point := ofComplex (⊥ : AbstractSimplicialComplex Unit)

local instance : IsEmpty (empty.Cell 1) := ⟨fun x => nomatch x.val 0⟩
local instance : Nonempty (point.Cell 1) := ⟨vertex _ ()⟩

variable (E : CohomologicalSpectralSequenceNat MHSCat.{0} 1) (h : PureRows E)
  (X : MHSCat.{v}) (Y : MHSCat.{0}) (d : ℕ)
  (p : MHS.Hom (X.str.tensor Y.str) (MHS.tate (-(d : ℤ))))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)
  (A : Abutment E 0 Y)

include h hp A in
example (e : empty.cochains ≅ rationalRow E 0) :
    Nonempty (Filtered.Graded X.str.W (2 * (d : ℤ)) ≃ₗ[ℚ] ℚ) :=
  ⟨empty.emptyBoundaryTopWeight d p A h e hp⟩

include h hp A in
example (e : point.cochains ≅ rationalRow E 0) :
    X.str.W (2 * (d : ℤ) - 1) = ⊤ :=
  point.weightBelowTop_of_vertex d p A h e hp

end AugmentedDegree
