module

public import StackMHS.Boundary.BranchComparison
public import StackMHS.Boundary.Singular

/-!
# Comparison from singular cohomology of ordered branches

The row input here consists of explicit maps from the first page to singular
H⁰ of spaces of ordered branches, injective with alternating image. Compatibility
with the first differential is an equality in the full singular cohomology
group. The comparison with signed cellular cochains follows by evaluation.

For a map in mixed Hodge structures, purity in row zero follows by strictness.
Purity in higher rows, convergence, the geometric description of this first
page and a perfect trace pairing are still needed for the surjection.
-/

@[expose] public noncomputable section

open CategoryTheory OAI.NumberTheory.Transcendence.Betti

universe v

namespace StackMHS.Boundary.TopBranches

open Weights Branches

variable (X : TopBranches) {E : CohomologicalSpectralSequenceNat MHSCat.{0} 1}

section FirstPage

variable (e : ∀ n, (E.page 1).X (n, 0) →ₗ[ℚ] cohom ℚ (X.Space n) 0)
  (hinj : ∀ n, Function.Injective (e n))
  (hrange : ∀ n, LinearMap.range (e n) = X.alternatingH0 n)

/-- Identify a single term via its inclusion into singular cohomology. -/
def termEquiv (n : ℕ) : (E.page 1).X (n, 0) ≃ₗ[ℚ] X.alternatingH0 n :=
  (LinearEquiv.ofInjective (e n) (hinj n)).trans (LinearEquiv.ofEq _ _ (hrange n))

@[simp] theorem termEquiv_apply (n : ℕ) (a : (E.page 1).X (n, 0)) :
    (X.termEquiv e hinj hrange n a).val = e n a := rfl

variable (comm : ∀ n a, e (n + 1) (MHSCat.hom ((E.page 1).d (n, 0) (n + 1, 0)) a) =
  ∑ i : Fin (n + 1), faceSign i • pullH ℚ (X.pull i.succAboveEmb) 0 (e n a))

/-- The bottom row is the actual signed complex on singular H⁰ classes. -/
def singularRowIso : X.singularCochains ≅ rationalRow E 0 :=
  rowIsoOfEquiv E 0 X.singularCochains (fun n => (X.termEquiv e hinj hrange n).symm) (by
    intro n a
    rw [singularCochains_d]
    change (X.termEquiv e hinj hrange (n + 1)).symm (X.differential n a) =
      MHSCat.hom ((E.page 1).d (n, 0) (n + 1, 0)) ((X.termEquiv e hinj hrange n).symm a)
    apply (X.termEquiv e hinj hrange (n + 1)).injective
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [differential_apply, termEquiv_apply, comm]
    have he : e n ((X.termEquiv e hinj hrange n).symm a) = a.val :=
      congrArg Subtype.val ((X.termEquiv e hinj hrange n).apply_symm_apply a)
    rw [he])

/-- Evaluation against a generator corresponding to the component of x
is ordinary evaluation of the given singular class at x. -/
theorem row_generator (n : ℕ) (a : (E.page 1).X (n, 0)) (x : X.Space n) :
    (((X.dualIso ≪≫ X.singularRowIso e hinj hrange comm).inv.f n) a :
      Module.Dual ℚ (X.components.Chains n)) (X.components.generator (X.component x)) =
        value x (e n a) := by
  change (X.components.dualChainsEquiv n).symm
    (X.alternatingEquiv n (X.termEquiv e hinj hrange n a))
    (X.components.generator (X.component x)) = _
  rw [dualChainsEquiv_symm_generator, alternatingEquiv_apply, termEquiv_apply, values_component]

end FirstPage

section Purity

open scoped StackMHS.Betti

variable [∀ n, Finite (ZerothHomotopy (X.Space n))]
  (e : ∀ n, MHS.Hom ((E.page 1).X (n, 0)).str (Betti.h0 (X.Space n)))
  (hinj : ∀ n, Function.Injective (e n).toLinearMap)

include e hinj

/-- An inclusion as mixed Hodge structures proves purity of the entire bottom row. -/
theorem bottomPure (n : ℕ) : ((E.page 1).X (n, 0)).str.IsPure 0 :=
  (Betti.h0_pure (X.Space n)).of_injective (e n) (hinj n)

/-- Only positive rows remain to be checked. -/
theorem pureRows_of_positive
    (h : ∀ n q : ℕ, 0 < q → ((E.page 1).X (n, q)).str.IsPure q) :
    PureRows E := by
  rintro ⟨n, _ | q⟩
  · exact X.bottomPure e hinj n
  · exact h n (q + 1) (Nat.succ_pos q)

end Purity

section Comparison

open scoped StackMHS.Betti

variable [∀ n, Finite (ZerothHomotopy (X.Space n))]
  (H : ℤ → MHSCat.{v}) (Hc : ℤ → MHSCat.{0}) (d : ℕ) (k : ℤ) (hk : -1 ≤ k)
  (p : MHS.Hom ((H (2 * (d : ℤ) - k - 1)).str.tensor (Hc (k + 1)).str)
    (MHS.tate (-(d : ℤ))))
  (A : Abutment E (augmentedDegree k hk) (Hc (k + 1)))
  (positive : ∀ n q : ℕ, 0 < q → ((E.page 1).X (n, q)).str.IsPure q)
  (e : ∀ n, MHS.Hom ((E.page 1).X (n, 0)).str (Betti.h0 (X.Space n)))
  (hinj : ∀ n, Function.Injective (e n).toLinearMap)
  (hrange : ∀ n, LinearMap.range (e n).toLinearMap = X.alternatingH0 n)
  (comm : ∀ n a, e (n + 1) (MHSCat.hom ((E.page 1).d (n, 0) (n + 1, 0)) a) =
    ∑ i : Fin (n + 1), faceSign i • pullH ℚ (X.pull i.succAboveEmb) 0 (e n a))
  (hp : (TensorProduct.curry p.toLinearMap).IsPerfPair)

/-- Top weight from the actual singular bottom-row maps. No identification on
cohomology, weight bound or finiteness of signed chains is an input. -/
def topWeightEquiv :
    Filtered.Graded (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ)) ≃ₗ[ℚ]
      reducedHomology X.components.chains k hk :=
  spectralTopWeightEquiv X.components.chains H Hc d k hk p A (X.pureRows_of_positive e hinj positive)
    (X.dualIso ≪≫ X.singularRowIso (fun n => (e n).toLinearMap) hinj hrange comm) hp

include A positive e hinj hrange comm hp in
/-- Conditional boundary surjection to the signed homology of path components.
The geometric inputs are the spectral sequence and its convergence, positive-row
purity, the first-page inclusions with their differential, and the perfect pairing. -/
theorem comparison_from_singular :
    ∃ f : H (2 * (d : ℤ) - k - 1) →ₗ[ℚ] reducedHomology X.components.chains k hk,
      Function.Surjective f ∧ LinearMap.ker f =
        (H (2 * (d : ℤ) - k - 1)).str.W (2 * (d : ℤ) - 1) := by
  let u := X.dualIso ≪≫ X.singularRowIso (fun n => (e n).toLinearMap) hinj hrange comm
  have h := X.pureRows_of_positive e hinj positive
  exact ⟨_, spectralComparison_surjective _ H Hc d k hk p A h u hp,
    spectralComparison_ker _ H Hc d k hk p A h u hp⟩

end Comparison

/-- Compatibility with pullback on the alternating H⁰ complexes supplies the
square needed for naturality of the boundary comparison. -/
theorem Hom.dualRow_comm {X Y : TopBranches}
    {E' : CohomologicalSpectralSequenceNat MHSCat.{0} 1}
    (f : Hom Y X) (φ : E ⟶ E') (e : X.singularCochains ≅ rationalRow E 0)
    (e' : Y.singularCochains ≅ rationalRow E' 0)
    (comm : f.cochainsMap ≫ e'.hom = e.hom ≫ rowMap φ 0) :
    dualComplexMap f.onComponents.chainsMap ≫ (Y.dualIso ≪≫ e').hom =
      (X.dualIso ≪≫ e).hom ≫ rowMap φ 0 := by
  rw [Iso.trans_hom, Iso.trans_hom, Hom.dualIso_naturality_assoc, comm, Category.assoc]

end StackMHS.Boundary.TopBranches
