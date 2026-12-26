module

public import StackMHS.Boundary.LabelMap
public import StackMHS.Boundary.CoinvariantComplex

/-!
# Permutation actions on the augmented boundary complex

A group acts on an ambient pair and permutes the closed pieces of a cover.
Each piece maps to the indicated translate over the union. Since each
piece is a closed immersion, the group laws on the intersection maps
follow automatically. Quotient chains impose both orientation signs
and the usual group coinvariant relations.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open StackMHS.Weights.SimplicialTower

namespace StackMHS.Boundary.ClosedFamily

variable {S : Scheme.{0}} {Z X : SFT S} {ι G : Type} [Group G]

/-- A left group action on the pair and on the labels, with compatible
maps of each closed piece. -/
structure LabelAction (D : ClosedFamily Z ι) (u : Z ⟶ X) (G : Type) [Group G] where
  ambient : G →* CategoryTheory.End X
  base : G →* CategoryTheory.End Z
  comm : ∀ g, (base g).asHom ≫ u = u ≫ (ambient g).asHom
  label : G →* Equiv.Perm ι
  piece : ∀ g i, D.piece i ⟶ D.piece (label g i)
  over : ∀ g i, piece g i ≫ D.inc (label g i) = D.inc i ≫ (base g).asHom

namespace LabelAction

variable {D : ClosedFamily Z ι} {u : Z ⟶ X} (b : LabelAction D u G)

/-- The labelled map associated to a group element. -/
def atElement (g : G) : LabelMap D D u u where
  ambient := (b.ambient g).asHom
  base := (b.base g).asHom
  comm := b.comm g
  label := b.label g
  piece := b.piece g
  over := b.over g

@[simp] theorem atElement_one : b.atElement 1 = LabelMap.id D u := by
  apply LabelMap.ext
  · change (b.ambient 1).asHom = 𝟙 _
    rw [map_one]; rfl
  · change (b.base 1).asHom = 𝟙 _
    rw [map_one]; rfl
  · change ⇑(b.label 1) = _root_.id
    rw [map_one]; rfl

theorem atElement_mul (g h : G) : b.atElement (g * h) = (b.atElement g).comp (b.atElement h) := by
  apply LabelMap.ext
  · change (b.ambient (g * h)).asHom = _
    rw [map_mul]; rfl
  · change (b.base (g * h)).asHom = _
    rw [map_mul]; rfl
  · change ⇑(b.label (g * h)) = _
    rw [map_mul]; rfl

variable [Finite ι] [IsLocallyNoetherian S] (s : S.pt ℂ)

/-- The signed chain action is induced by maps of intersections. -/
def onChains : G →* CategoryTheory.End (D.strata s u).chains where
  toFun g := .of ((b.atElement g).toMap.strataChains s)
  map_one' := by rw [b.atElement_one, LabelMap.toMap_id, Map.strataChains_id]; rfl
  map_mul' g h := by rw [b.atElement_mul, LabelMap.toMap_comp, Map.strataChains_comp]; rfl

theorem onChains_apply (g : G) {n : ℕ} (t : Fin (n + 1) ↪ ι)
    (x : ZerothHomotopy ((D.stratum t).pt s)) :
    (b.onChains s g).asHom.f (n + 1) ((D.strata s u).generator (n := n + 1) ⟨t, x⟩) =
      (D.strata s u).generator (n := n + 1)
        ⟨t.trans (b.label g).toEmbedding, componentMap s ((b.atElement g).stratumMap t) x⟩ :=
  (b.atElement g).strataChains_apply s t x ((b.label g).injective.comp t.injective)

/-- The augmented signed chain complex modulo the group action. -/
abbrev quotientChains := GroupComplex.quotient (b.onChains s)

theorem finite_quotient (n : ℕ) : FiniteDimensional ℚ ((b.quotientChains s).X n) :=
  let := D.finite_strata_chains s u n
  GroupComplex.finite_quotient (b.onChains s) n

/-- The class of an ordered stratum in the group quotient. -/
def generator {n : ℕ} (x : (D.strata s u).Cell n) : (b.quotientChains s).X n :=
  (GroupComplex.projection (b.onChains s)).f n ((D.strata s u).generator x)

theorem generator_translate (g : G) {n : ℕ} (t : Fin (n + 1) ↪ ι)
    (x : ZerothHomotopy ((D.stratum t).pt s)) :
    b.generator s (n := n + 1) ⟨t.trans (b.label g).toEmbedding,
        componentMap s ((b.atElement g).stratumMap t) x⟩ =
      b.generator s (n := n + 1) ⟨t, x⟩ := by
  rw [generator, ← b.onChains_apply, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
    GroupComplex.act_projection]
  rfl

theorem generator_relabel {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : (D.strata s u).Cell n) :
    b.generator s ((D.strata s u).relabel σ x) = Branches.permSign σ • b.generator s x := by
  rw [generator, Branches.generator_relabel, map_smul]
  rfl

/-- A quotient cell with a group element reversing its orientation is zero.
The hypothesis includes both the permutation and the path component. -/
theorem generator_zero_of_odd (g : G) {n : ℕ} (t : Fin (n + 1) ↪ ι)
    (x : ZerothHomotopy ((D.stratum t).pt s)) (σ : Equiv.Perm (Fin (n + 1)))
    (hσ : Branches.permSign σ = -1)
    (hx : (D.strata s u).relabel σ ⟨t, x⟩ =
      ⟨t.trans (b.label g).toEmbedding, componentMap s ((b.atElement g).stratumMap t) x⟩) :
    b.generator s (n := n + 1) ⟨t, x⟩ = 0 := by
  have h := b.generator_translate s g t x
  rw [← hx, b.generator_relabel, hσ, neg_one_smul] at h
  have h₂ : (2 : ℚ) • b.generator s (n := n + 1) ⟨t, x⟩ = 0 := by
    rw [two_smul, ← eq_neg_iff_add_eq_zero]
    exact h.symm
  exact (smul_eq_zero.mp h₂).resolve_left two_ne_zero

theorem generator_ext {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    {φ ψ : (b.quotientChains s).X n →ₗ[ℚ] V}
    (h : ∀ x : (D.strata s u).Cell n, φ (b.generator s x) = ψ (b.generator s x)) : φ = ψ := by
  apply Representation.Coinvariants.hom_ext
  exact (D.strata s u).chains_ext (fun x => h x)

/-- The differential uses signed faces even after dividing by the action. -/
theorem boundary_generator {n : ℕ} (x : (D.strata s u).Cell (n + 1)) :
    (b.quotientChains s).d (n + 1) n (b.generator s x) =
      ∑ i : Fin (n + 1), Branches.faceSign i • b.generator s ((D.strata s u).face i x) := by
  rw [generator, ← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply,
    Branches.chains_d]
  change (GroupComplex.projection (b.onChains s)).f n
    ((D.strata s u).boundary n ((D.strata s u).generator x)) = _
  rw [Branches.boundary_generator, map_sum]
  simp only [generator, map_smul]

variable [Finite G]

/-- Reduced homology of the quotient is the space of coinvariants on
reduced homology of the original intersection complex. -/
def quotientHomology (k : ℤ) (hk : -1 ≤ k) :
    (GroupComplex.homology (b.onChains s) (augmentedDegree k hk)).Coinvariants ≃ₗ[ℚ]
      reducedHomology (b.quotientChains s) k hk :=
  GroupComplex.homologyEquiv (b.onChains s) (augmentedDegree k hk)

/-- Reduced cohomology of the quotient identifies with the fixed classes. -/
def quotientCohomology (k : ℤ) (hk : -1 ≤ k) :
    reducedCohomology (b.quotientChains s) k hk ≃ₗ[ℚ]
      (GroupComplex.cohomology (b.onChains s) (augmentedDegree k hk)).invariants :=
  GroupComplex.cohomologyEquiv (b.onChains s) (augmentedDegree k hk)

end LabelAction

end StackMHS.Boundary.ClosedFamily
