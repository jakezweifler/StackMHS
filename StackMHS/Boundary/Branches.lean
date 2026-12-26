module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Data.Rat.Cast.Order

/-!
# Ordered branches and symmetric Δ-complexes

Use the skeleton of finite sets and injections, including the empty set.
An element of `B.Cell n` is an (n − 1)-cell with n ordered branches. Restriction
along an injection forgets the unselected branches and relabels the others.
No freeness of the permutation action or identification of cells by vertex sets
is imposed. This is the symmetric Δ-complex convention of Chan, Galatius and
Payne, *Tropical curves, graph complexes, and top weight cohomology of M_g*, §2.

The full injection category is needed here. The order embeddings in mathlib's
semi-simplex category alone cannot encode branch permutations.
-/

@[expose] public noncomputable section

open Equiv

universe u v w

namespace StackMHS.Boundary

/-- A contravariant diagram of sets on finite sets and injections, including
the augmentation in degree zero. -/
structure Branches where
  /-- Ordered cells indexed by their number of branches. -/
  Cell : ℕ → Type u
  /-- Restriction along any injection of branch labels. -/
  pull {m n : ℕ} : (Fin m ↪ Fin n) → Cell n → Cell m
  pull_refl {n : ℕ} (x : Cell n) : pull (Function.Embedding.refl _) x = x
  pull_trans {l m n : ℕ} (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) (x : Cell n) :
    pull f (pull g x) = pull (f.trans g) x

namespace Branches

variable {n : ℕ} (B : Branches.{u})

/-- Delete the indicated branch and keep the remaining labels in increasing order. -/
def face (i : Fin (n + 1)) (x : B.Cell (n + 1)) : B.Cell n :=
  B.pull i.succAboveEmb x

/-- Left relabelling action of the symmetric group. -/
def relabel (σ : Perm (Fin n)) (x : B.Cell n) : B.Cell n :=
  B.pull σ.symm.toEmbedding x

@[simp] theorem relabel_one (x : B.Cell n) : B.relabel 1 x = x := B.pull_refl x

theorem relabel_mul (σ τ : Perm (Fin n)) (x : B.Cell n) :
    B.relabel (σ * τ) x = B.relabel σ (B.relabel τ x) :=
  (B.pull_trans σ.symm.toEmbedding τ.symm.toEmbedding x).symm

/-- The two orders of deleting a fixed pair of branches give the same cell. -/
theorem face_face (i : Fin (n + 2)) (j : Fin (n + 1)) (x : B.Cell (n + 2)) :
    B.face (j.predAbove i) (B.face (i.succAbove j) x) = B.face j (B.face i x) := by
  simp only [face, pull_trans]
  congr 1
  exact Function.Embedding.ext (Fin.succAbove_succAbove_succAbove_predAbove i j)

/-- No nontrivial sign relation occurs at the augmentation or vertex level. -/
theorem perm_eq_one_of_le_one (σ : Perm (Fin n)) (hn : n ≤ 1) : σ = 1 := by
  ext i
  omega

/-- Rational sign of an ordering of n branches. -/
def permSign (σ : Perm (Fin n)) : ℚ := (σ.sign : ℤ)

@[simp] theorem permSign_one : permSign (1 : Perm (Fin n)) = 1 := by simp [permSign]

@[simp] theorem permSign_mul (σ τ : Perm (Fin n)) :
    permSign (σ * τ) = permSign σ * permSign τ := by simp [permSign]

@[simp] theorem permSign_swap {i j : Fin n} (h : i ≠ j) :
    permSign (Equiv.swap i j) = -1 := by simp [permSign, Perm.sign_swap h]

/-- Sign in the oriented boundary, starting with + at the zeroth face. -/
def faceSign (i : Fin n) : ℚ := (-1 : ℚ) ^ i.val

/-- Removing a label from a permutation induces a permutation of the remaining
labels. Comparing signs of the two decompositions supplies the boundary sign. -/
theorem perm_delete (σ : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ τ : Perm (Fin n),
      (∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j)) ∧
      faceSign (σ i) * permSign τ = permSign σ * faceSign i := by
  cases n with
  | zero =>
    have h : σ = 1 := perm_eq_one_of_le_one σ le_rfl
    subst σ
    exact ⟨1, fun j => Fin.elim0 j, by simp⟩
  | succ n =>
    obtain ⟨⟨j, τ⟩, h⟩ := Perm.decomposeFin'.symm.surjective
      (σ * Perm.decomposeFin'Symm i 1)
    rw [Perm.decomposeFin'_symm] at h
    have hj : j = σ i := congrArg (fun ρ : Perm (Fin (n + 2)) => ρ 0) h
    subst j
    refine ⟨τ, fun k => ?_, ?_⟩
    · exact congrArg (fun ρ : Perm (Fin (n + 2)) => ρ k.succ) h.symm
    · have hs := congrArg permSign h
      simpa [faceSign, permSign] using hs

/-- Reordering before deletion reorders the surviving branches. The sign
formula makes the alternating sum descend to signed coinvariants. -/
theorem face_relabel (σ : Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ∃ τ : Perm (Fin n),
      (∀ x, B.face (σ i) (B.relabel σ x) = B.relabel τ (B.face i x)) ∧
      faceSign (σ i) * permSign τ = permSign σ * faceSign i := by
  obtain ⟨τ, hτ, hs⟩ := perm_delete σ i
  refine ⟨τ, fun x => ?_, hs⟩
  simp only [face, relabel, pull_trans]
  congr 1
  apply Function.Embedding.ext
  intro j
  change σ.symm ((σ i).succAbove j) = i.succAbove (τ.symm j)
  apply σ.injective
  rw [σ.apply_symm_apply, hτ, τ.apply_symm_apply]

/-- Exchanging the order of two distinct deletions reverses the product of signs. -/
theorem faceSign_exchange (i : Fin (n + 2)) (j : Fin (n + 1)) :
    faceSign (i.succAbove j) * faceSign (j.predAbove i) = -(faceSign i * faceSign j) := by
  simp only [faceSign, ← pow_add]
  cases Fin.lt_or_le j.castSucc i with
  | inl h =>
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have hi : i.val + j.val = j.castSucc.val + (i.pred (by rintro rfl; exact Fin.not_lt_zero _ h)).val + 1 := by
      simp only [Fin.val_castSucc, Fin.val_pred]
      omega
    rw [hi, pow_succ, mul_neg_one, neg_neg]
  | inr h =>
    rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    simp only [Fin.val_succ, Fin.coe_castPred]
    rw [show j.val + 1 + i.val = i.val + j.val + 1 by omega, pow_succ, mul_neg_one]

/-- A map of symmetric Δ-complexes preserves all relabellings and face maps. -/
@[ext]
structure Hom (B : Branches.{u}) (D : Branches.{v}) where
  app (n : ℕ) : B.Cell n → D.Cell n
  naturality {m n : ℕ} (f : Fin m ↪ Fin n) (x : B.Cell n) :
    app m (B.pull f x) = D.pull f (app n x)

namespace Hom

variable {B : Branches.{u}} {D : Branches.{v}} {E : Branches.{w}}

def id (B : Branches.{u}) : Hom B B where
  app _ x := x
  naturality _ _ := rfl

def comp (g : Hom D E) (f : Hom B D) : Hom B E where
  app n x := g.app n (f.app n x)
  naturality i x := by rw [f.naturality, g.naturality]

@[simp] theorem app_face (f : Hom B D) (i : Fin (n + 1)) (x : B.Cell (n + 1)) :
    f.app n (B.face i x) = D.face i (f.app (n + 1) x) :=
  f.naturality _ _

@[simp] theorem app_relabel (f : Hom B D) (σ : Perm (Fin n)) (x : B.Cell n) :
    f.app n (B.relabel σ x) = D.relabel σ (f.app n x) :=
  f.naturality _ _

end Hom

section SimplicialComplex

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- The ordinary simplicial case, including the empty face even though
mathlib lists only the nonempty faces in `K.faces`. -/
def ofComplex : Branches.{u} where
  Cell n := {v : Fin n ↪ V // (Finset.univ.map v).Nonempty → Finset.univ.map v ∈ K.faces}
  pull f x := ⟨f.trans x.val, by
    intro h
    have hs : Finset.univ.map (f.trans x.val) ⊆ Finset.univ.map x.val := by
      intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact Finset.mem_map.mpr ⟨f i, Finset.mem_univ _, rfl⟩
    exact (K.isRelLowerSet_faces (x.property (h.mono hs))).2 hs h⟩
  pull_refl _ := rfl
  pull_trans _ _ _ := rfl

/-- The unique empty label set. -/
def emptyCell : (ofComplex K).Cell 0 :=
  ⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩, by simp⟩

instance : Unique ((ofComplex K).Cell 0) where
  default := emptyCell K
  uniq _ := Subtype.ext (Function.Embedding.ext fun i => Fin.elim0 i)

/-- A one-branch cell, or vertex. -/
def vertex (v : V) : (ofComplex K).Cell 1 :=
  ⟨⟨fun _ => v, fun _ _ _ => Subsingleton.elim _ _⟩, by
    intro _
    rw [Finset.univ_unique, Finset.map_singleton]
    exact K.singleton_mem v⟩

@[simp] theorem face_vertex (v : V) : (ofComplex K).face 0 (vertex K v) = emptyCell K :=
  Subsingleton.elim _ _

instance [Finite V] (n : ℕ) : Finite ((ofComplex K).Cell n) :=
  inferInstanceAs (Finite {v : Fin n ↪ V //
    (Finset.univ.map v).Nonempty → Finset.univ.map v ∈ K.faces})

/-- The discrete simplicial complex has no positive-dimensional cells. -/
theorem discrete_isEmpty {n : ℕ} (hn : 2 ≤ n) :
    IsEmpty ((ofComplex (⊥ : AbstractSimplicialComplex V)).Cell n) := by
  constructor
  intro x
  have hc : (Finset.univ.map x.val).card = n := by simp
  have h : (Finset.univ.map x.val).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := x.property h
  rw [hv, Finset.card_singleton] at hc
  omega

end SimplicialComplex

end Branches
end StackMHS.Boundary
