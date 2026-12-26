/-
The kernel argument adapts the methods of OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Betti/Subdivision.lean,
Test.Subdivides.solve_zero and Test.Subdivides.exact.
StackMHS extends the vanishing argument to the kernel of an arbitrary pullback
and uses this to prove Čech descent for maps with local sections.
-/
module

public import StackMHS.Descent.CechRows
public import StackMHS.Betti.Singular.Subdivision

/-!
# Singular cohomological descent for maps admitting local sections

The horizontal Čech rows are exact in simplicial degrees ≥ 0. The kernel
at the augmentation consists of cochains that vanish on every simplex
lifting to the covering space. Local sections imply these cochains are
locally zero. The barycentric subdivision primitive preserves vanishing on
liftable simplices, as each affine subsimplex of a liftable simplex lifts.
Thus the kernel is acyclic, giving descent in all degrees for any coefficient
ring. There is no metrizability assumption on the spaces.

We use the subdivision primitive from the port of OpenAI's
`Geo/Betti/Subdivision.lean`. The new vanishing lemma below strengthens the
subset version `Betti.Test.Subdivides.solve_zero` to arbitrary pullbacks.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Betti
open scoped Simplicial

namespace StackMHS.Descent.LocalSections
open CechZero CechRows SimplicialCell SimplicialBetti

variable {E B : TopCat.{0}} (p : E ⟶ B) {A : Type} [AddCommGroup A]

/-- A cochain has zero pullback precisely when it vanishes on
simplices admitting a lift along p. -/
theorem pull_zero_iff (n : ℕ) (c : (cochain A B).E n) :
    (pull A p.hom).f n c = 0 ↔ ∀ s : C(simplex n, E), Betti.eval n rfl c (p.hom.comp s) = 0 :=
  ⟨fun h s => congrFun h s, fun h => funext h⟩

/-- Local sections suffice to show that a cochain killed after pullback
is zero on all simplices in sufficiently small open sets. -/
theorem locallyZero_of_pull_zero (h : HasLocalSections p) {i : ℤ}
    (c : (cochain A B).E i) (hc : (pull A p.hom).f i c = 0) :
    Test.LocallyZero (X := Test.all B) c := by
  intro b
  obtain ⟨U, hU, s, hs, hps⟩ := h b
  refine ⟨interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU, ?_⟩
  cases i with
  | negSucc k =>
    rw [show c = 0 from (Betti.isGE (A := A) (X := B) _ (by omega)).elim _ _, map_zero]
  | ofNat n =>
    refine (Test.res_zero_iff (X := Test.all B) (A := A) (U := interior U) n rfl c).mpr fun t ht => ?_
    let γ : C(simplex n, B) := t
    have hu : ∀ z, γ z ∈ U := fun z => interior_subset (ht z)
    let σ : C(simplex n, E) := ⟨s ∘ γ, hs.comp_continuous γ.continuous hu⟩
    have e : p.hom.comp σ = γ := ContinuousMap.ext fun z => hps _ (hu z)
    have hc' := (pull_zero_iff p n c).mp hc σ
    rw [e] at hc'
    exact hc'

/-- Barycentric subdivision produces a primitive in the kernel of an
arbitrary pullback. This only uses the vanishing on liftable simplices,
independently of whether p has local sections. -/
theorem solve_pull_zero (n : ℕ) (c : (cochain A B).E ((n+1 : ℕ) : ℤ))
    (hc : (pull A p.hom).f _ c = 0) :
    (pull A p.hom).f n ((Test.subdivides_all (Z := B)).solve c) = 0 := by
  apply (pull_zero_iff p n _).mpr
  intro s
  let H := Test.subdivides_all (Z := B)
  have ht : H.tuple c (m := n) (p.hom.comp s) = 0 := by
    funext v
    have h := (pull_zero_iff p (n+1) c).mp hc (s.comp (Subdivision.mix v))
    have e : H.restrict (p.hom.comp s) v = p.hom.comp (s.comp (Subdivision.mix v)) :=
      (Test.all B).inj (n+1) (H.eval_restrict (p.hom.comp s) v)
    change SS.eval (n+1) rfl (K := (Test.all B).K) (A := A) c
      (H.restrict (p.hom.comp s) v) = 0
    rw [e]
    exact h
  change Subdivision.primitive Subdivision.center (H.tuple c (p.hom.comp s))
    Subdivision.vertices = 0
  rw [ht, Subdivision.primitive_zero]
  rfl

/-- The cochains killed on pullback form an acyclic complex. -/
theorem pull_kernel_acyclic (h : HasLocalSections p) {i j : ℤ}
    (e : i+1 = j) (c : (cochain A B).E j)
    (hz : (cochain A B).Cycle c) (hc : (pull A p.hom).f j c = 0) :
    ∃ y, (cochain A B).d e y = c ∧ (pull A p.hom).f i y = 0 := by
  have h0 := locallyZero_of_pull_zero p h c hc
  by_cases hj : 0 < j
  · lift i to ℕ using by omega
    obtain rfl : j = ((i+1 : ℕ) : ℤ) := by omega
    exact ⟨_, (Test.subdivides_all (Z := B)).d_solve h0 hz, solve_pull_zero p i c hc⟩
  · have hc' : c = 0 := by
      rcases (not_lt.mp hj).eq_or_lt with rfl | hl
      · exact h0.degree_zero
      · exact (Betti.isGE (A := A) (X := B) j hl).elim _ _
    exact ⟨0, (map_zero _).trans hc'.symm, map_zero _⟩

theorem localSections_base (h : HasLocalSections p) : HasLocalSections (base p 0) := by
  intro b
  obtain ⟨U, hU, s, hs, hps⟩ := h b
  refine ⟨U, hU, (CechZero.vertex p) ∘ s,
    (CechZero.vertex p).hom.continuous.comp_continuousOn hs, ?_⟩
  intro z hz
  exact (vertex_base_apply p (s z)).trans (hps z hz)

theorem edgeKernelAcyclic (h : HasLocalSections p) (A : Type) [AddCommGroup A] :
    EdgeKernelAcyclic (singular A) (diagram p) :=
  fun e c hz hc => pull_kernel_acyclic (base p 0) (localSections_base p h) e c hz hc

variable (R : Type) [Ring R] (a : ℤ)

/-- The actual linear map from singular cohomology of B to the stabilized
total cohomology of the Čech nerve of p. -/
def comparison : cohom R B a →ₗ[R] HS (𝟭 TopCat) R (nerve p) a :=
  comparisonS (𝟭 TopCat) R a (diagram p)

/-- Descent for the Čech nerve of any continuous map having local
continuous sections. No local path connectedness, separation, or
metrizability hypotheses are imposed. -/
theorem bijective_comparison (h : HasLocalSections p) :
    Function.Bijective (comparison p R a) :=
  bijective_comparisonS (diagram p) (𝟭 TopCat) R a (rowExact p R) (edgeKernelAcyclic p h R)

/-- Every integer cohomological degree descends along local sections. -/
def descent (h : HasLocalSections p) :
    cohom R B a ≃ₗ[R] HS (𝟭 TopCat) R (nerve p) a :=
  LinearEquiv.ofBijective (comparison p R a) (bijective_comparison p R a h)

@[simp] theorem descent_apply (h : HasLocalSections p) (x : cohom R B a) :
    descent p R a h x = comparison p R a x := rfl

/-- In particular, the full Čech descent comparison for a surjective
local homeomorphism is a linear equivalence. -/
def ofLocalHomeomorph (hs : Function.Surjective p) (hl : IsLocalHomeomorph p) :
    cohom R B a ≃ₗ[R] HS (𝟭 TopCat) R (nerve p) a :=
  descent p R a (hasLocalSections_of_localHomeomorph p hs hl)

/-- The comparison is natural for any commutative square, even before
assuming the existence of local sections. -/
theorem comparison_natural {E' B' : TopCat.{0}} {q : E' ⟶ B'}
    (f : Arrow.mk p ⟶ Arrow.mk q) (x : cohom R B' a) :
    pullS (𝟭 TopCat) R a (Arrow.mapCechNerve f) (comparison q R a x) =
      comparison p R a (Betti.pullH R f.right.hom a x) :=
  comparisonS_natural (𝟭 TopCat) R a (Arrow.mapAugmentedCechNerve f) x

/-- The inverse comparison is also natural for commuting squares of covers. -/
theorem descent_symm_natural {E' B' : TopCat.{0}} {q : E' ⟶ B'}
    (f : Arrow.mk p ⟶ Arrow.mk q) (h : HasLocalSections p) (h' : HasLocalSections q)
    (x : HS (𝟭 TopCat) R (nerve q) a) :
    (descent p R a h).symm (pullS (𝟭 TopCat) R a (Arrow.mapCechNerve f) x) =
      Betti.pullH R f.right.hom a ((descent q R a h').symm x) := by
  apply (descent p R a h).injective
  rw [LinearEquiv.apply_symm_apply, descent_apply, ← comparison_natural p R a f]
  exact congrArg _ ((descent q R a h').apply_symm_apply x).symm

/-- Two morphisms of Čech nerves over a given base map have identical
pullbacks if the target has local sections. -/
theorem pullS_eq_of_right_eq {E' B' : TopCat.{0}} {q : E' ⟶ B'}
    (f g : Arrow.mk p ⟶ Arrow.mk q) (e : f.right = g.right) (h' : HasLocalSections q) :
    pullS (𝟭 TopCat) R a (Arrow.mapCechNerve f) =
      pullS (𝟭 TopCat) R a (Arrow.mapCechNerve g) := by
  ext x
  obtain ⟨y, rfl⟩ := (bijective_comparison q R a h').surjective x
  erw [comparison_natural p R a f, comparison_natural p R a g, e]

variable {E' E'' : TopCat.{0}} {q : E' ⟶ B} {r : E'' ⟶ B}

/-- Canonical identification between the two Čech computations over
the same base. No map between the covering spaces is required. -/
def transfer (h : HasLocalSections p) (h' : HasLocalSections q) :
    HS (𝟭 TopCat) R (nerve q) a ≃ₗ[R] HS (𝟭 TopCat) R (nerve p) a :=
  (descent q R a h').symm.trans (descent p R a h)

theorem transfer_trans (h : HasLocalSections p) (h' : HasLocalSections q)
    (h'' : HasLocalSections r) :
    (transfer q R a h' h'').trans (transfer p R a h h') = transfer p R a h h'' := by
  ext x
  simp only [transfer, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

/-- A refinement over the identity induces the canonical identification. -/
theorem pullS_eq_transfer (f : Arrow.mk p ⟶ Arrow.mk q) (e : f.right = 𝟙 B)
    (h : HasLocalSections p) (h' : HasLocalSections q) :
    pullS (𝟭 TopCat) R a (Arrow.mapCechNerve f) = (transfer p R a h h').toLinearMap := by
  ext x
  obtain ⟨y, rfl⟩ := (descent q R a h').surjective x
  change pullS (𝟭 TopCat) R a _ (comparison q R a y) =
    descent p R a h ((descent q R a h').symm (descent q R a h' y))
  erw [comparison_natural p R a f, LinearEquiv.symm_apply_apply, e]
  change comparison p R a (Betti.pullH R (.id B) a y) = comparison p R a y
  rw [Betti.pullH_id]
  rfl

end StackMHS.Descent.LocalSections
