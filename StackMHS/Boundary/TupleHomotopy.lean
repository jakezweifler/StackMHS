module

public import StackMHS.Boundary.Ordinary
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# A cochain homotopy for signed averaging

For a diagram with all reindexing maps, including repeats, the ordinary
cochains and their alternating subcomplex are homotopy equivalent. The
homotopy is constructed on the representable tuple diagrams. In each
positive degree we prepend a fixed label on the universal simplex, then
extend the resulting operator by evaluation on each tuple. The identity is
proved by induction, including the augmentation.

This is the acyclic models argument for alternating Čech cochains, written
out for rational functions. It does not assert a quasi-isomorphism for a
symmetric Δ-complex admitting only injections.
-/

@[expose] public noncomputable section

open CategoryTheory Equiv

universe u

namespace StackMHS.Boundary

/-- A contravariant diagram on finite sets, with an augmentation at zero. -/
structure TupleDiagram where
  Cell : ℕ → Type u
  pull {m n : ℕ} : (Fin m → Fin n) → Cell n → Cell m
  pull_id {m : ℕ} (x : Cell m) : pull id x = x
  pull_comp {l m n : ℕ} (f : Fin l → Fin m) (g : Fin m → Fin n) (x : Cell n) :
    pull f (pull g x) = pull (g ∘ f) x

namespace TupleDiagram

open Branches

variable (D : TupleDiagram.{u}) {m n k : ℕ}

/-- Forget the diagonals, retaining restrictions and permutations. -/
abbrev branches : Branches.{u} where
  Cell := D.Cell
  pull f := D.pull f
  pull_refl := D.pull_id
  pull_trans f g := D.pull_comp f g

/-- The universal diagram of tuples of k labels. -/
abbrev standard (k : ℕ) : TupleDiagram.{0} where
  Cell m := Fin m → Fin k
  pull f t := t ∘ f
  pull_id _ := rfl
  pull_comp _ _ _ := rfl

/-- Pull a cochain back to the universal model of one tuple. -/
def evaluate (x : D.Cell k) (m : ℕ) :
    (D.Cell m → ℚ) →ₗ[ℚ] ((Fin m → Fin k) → ℚ) where
  toFun a f := a (D.pull f x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem evaluate_apply (x : D.Cell k) (a : D.Cell m → ℚ) (f : Fin m → Fin k) :
    D.evaluate x m a f = a (D.pull f x) := rfl

/-- The cochain operation on all tuples determined by a functional on one model. -/
abbrev Op (n : ℕ) := ((Fin (n + 1) → Fin n) → ℚ) →ₗ[ℚ] ℚ

def operate (H : Op n) : (D.Cell (n + 1) → ℚ) →ₗ[ℚ] (D.Cell n → ℚ) where
  toFun a x := H (D.evaluate x _ a)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

@[simp] theorem operate_apply (H : Op n) (a : D.Cell (n + 1) → ℚ) (x : D.Cell n) :
    D.operate H a x = H (D.evaluate x _ a) := rfl

/-- Evaluation at a tuple commutes with the differential. -/
theorem evaluate_d (x : D.Cell k) (a : D.Cell m → ℚ) :
    D.evaluate x _ (D.branches.d m a) = (standard k).branches.d m (D.evaluate x m a) := by
  funext t
  rw [evaluate_apply, D.branches.d_apply a (D.pull t x), (standard k).branches.d_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change faceSign i * a (D.pull i.succAbove (D.pull t x)) =
    faceSign i * a (D.pull (t ∘ i.succAbove) x)
  rw [pull_comp]

theorem evaluate_average (x : D.Cell k) (a : D.Cell m → ℚ) :
    D.evaluate x _ (D.branches.average m a) =
      (standard k).branches.average m (D.evaluate x m a) := by
  funext t
  rw [evaluate_apply, D.branches.average_apply a (D.pull t x), (standard k).branches.average_apply]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  change permSign σ * a (D.pull σ (D.pull t x)) = permSign σ * a (D.pull (t ∘ σ) x)
  rw [pull_comp]

theorem evaluate_operate (x : D.Cell k) (H : Op n) (a : D.Cell (n + 1) → ℚ) :
    D.evaluate x _ (D.operate H a) = (standard k).operate H (D.evaluate x _ a) := by
  funext t
  apply congrArg H
  funext f
  exact congrArg a (D.pull_comp f t x)

/-- The part of the homotopy identity still to be produced by the next operator. -/
def remainder (H : Op n) : Module.End ℚ (D.Cell (n + 1) → ℚ) :=
  D.branches.average (n + 1) - LinearMap.id - (D.branches.d n).comp (D.operate H)

theorem remainder_apply (H : Op n) (a : D.Cell (n + 1) → ℚ) :
    D.remainder H a = D.branches.average (n + 1) a - a - D.branches.d n (D.operate H a) := rfl

theorem evaluate_remainder (x : D.Cell k) (H : Op n) (a : D.Cell (n + 1) → ℚ) :
    D.evaluate x _ (D.remainder H a) = (standard k).remainder H (D.evaluate x _ a) := by
  rw [remainder_apply, map_sub, map_sub, evaluate_average, evaluate_d, evaluate_operate]
  rfl

/-- Coning in the universal model by adding a chosen label at the front. -/
def cone (v : Fin k) (m : ℕ) :
    ((Fin (m + 1) → Fin k) → ℚ) →ₗ[ℚ] ((Fin m → Fin k) → ℚ) where
  toFun a t := a (Fin.cons (α := fun _ => Fin k) v t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem face_cons_zero (v : Fin k) (t : Fin (n + 1) → Fin k) :
    (standard k).branches.face 0 (Fin.cons (α := fun _ => Fin k) v t) = t := by
  funext i
  change Fin.cons (α := fun _ => Fin k) v t ((0 : Fin (n + 2)).succAbove i) = _
  simp

private theorem face_cons_succ (v : Fin k) (t : Fin (n + 1) → Fin k) (i : Fin (n + 1)) :
    (standard k).branches.face i.succ (Fin.cons (α := fun _ => Fin k) v t) =
      Fin.cons (α := fun _ => Fin k) v ((standard k).branches.face i t) := by
  funext j
  change Fin.cons (α := fun _ => Fin k) v t (i.succ.succAbove j) = Fin.cons (α := fun _ => Fin k) v (t ∘ i.succAbove) j
  cases j using Fin.cases with
  | zero => simp
  | succ => simp

/-- Contraction of the standard tuple diagram in positive degrees. -/
theorem cone_d (v : Fin k) (a : (Fin (n + 1) → Fin k) → ℚ) :
    cone v (n + 1) ((standard k).branches.d (n + 1) a) =
      a - (standard k).branches.d n (cone v n a) := by
  funext t
  change (standard k).branches.d (n + 1) a (Fin.cons (α := fun _ => Fin k) v t) = _
  rw [d_apply, Fin.sum_univ_succ, face_cons_zero, Pi.sub_apply, d_apply]
  simp only [face_cons_succ, faceSign, Fin.val_zero, Fin.val_succ, pow_zero, one_mul,
    pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  rfl

/-- The next operator is fixed by its value on the universal (n+1)-tuple. -/
def nextOp (H : Op n) : Op (n + 1) :=
  (LinearMap.proj (R := ℚ) (φ := fun _ : Fin (n + 1) → Fin (n + 1) => ℚ) id).comp
    (((standard (n + 1)).remainder H).comp (cone 0 (n + 1)))

def operator : ∀ n : ℕ, Op n
  | 0 => 0
  | n + 1 => nextOp (operator n)

/-- Once the remainder kills coboundaries on the universal model, coning
constructs the homotopy identity in this degree on every diagram. -/
theorem nextOp_d (H : Op n) (h : ∀ a : (Fin n → Fin (n + 1)) → ℚ,
    (standard (n + 1)).remainder H ((standard (n + 1)).branches.d n a) = 0)
    (a : D.Cell (n + 1) → ℚ) :
    D.operate (nextOp H) (D.branches.d (n + 1) a) = D.remainder H a := by
  funext x
  rw [operate_apply, evaluate_d]
  change (standard (n + 1)).remainder H
    (cone 0 (n + 1) ((standard (n + 1)).branches.d (n + 1) (D.evaluate x _ a))) id = _
  rw [cone_d, map_sub, h, sub_zero, ← evaluate_remainder, evaluate_apply, pull_id]

/-- The inductive obstruction vanishes since the signed projection commutes
with the differential and the previous remainder already has a primitive. -/
theorem remainder_d (n : ℕ) (X : TupleDiagram.{0}) (a : X.Cell n → ℚ) :
    X.remainder (operator n) (X.branches.d n a) = 0 := by
  induction n generalizing X with
  | zero =>
    have hz : X.operate (operator 0) = 0 := by ext; rfl
    have ha : a ∈ X.branches.alternating 0 := by
      rw [X.branches.alternating_eq_top (by decide)]
      exact Submodule.mem_top
    rw [remainder_apply, hz, LinearMap.zero_apply, map_zero, average_d, X.branches.average_fixed ha,
      sub_self, sub_zero]
  | succ n ih =>
    rw [remainder_apply, operator, nextOp_d _ _ (ih (standard (n + 1))), remainder_apply, map_sub, map_sub,
      d_sq, average_d, sub_zero, sub_self]

/-- The normalized signed projection is cochain homotopic to the identity
in positive degrees, with no assumptions on permutation stabilizers. -/
theorem homotopy (a : D.Cell (n + 1) → ℚ) :
    D.operate (operator (n + 1)) (D.branches.d (n + 1) a) =
      D.branches.average (n + 1) a - a - D.branches.d n (D.operate (operator n) a) :=
  D.nextOp_d _ (remainder_d n (standard (n + 1))) a

open HomologicalComplex

/-- The signed projection acts trivially on ordinary cohomology. -/
theorem average_homology (n : ℕ) :
    homologyMap (D.branches.projection ≫ D.branches.inclusion) n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ _ x
  let K := D.branches.ordinary
  let p := D.branches.projection ≫ D.branches.inclusion
  change homologyMap p n (K.homologyπ n z) = K.homologyπ n z
  rw [homologyMap_on_cycle, ← sub_eq_zero, ← map_sub, homologyπ_eq_zero_iff, map_sub, cyclesMap_apply]
  cases n with
  | zero =>
    have ha : K.iCycles 0 z ∈ D.branches.alternating 0 := by
      rw [D.branches.alternating_eq_top (by decide)]
      exact Submodule.mem_top
    have hp : p.f 0 (K.iCycles 0 z) = K.iCycles 0 z := D.branches.average_fixed ha
    rw [hp, sub_self]
    exact Submodule.zero_mem _
  | succ n =>
    have hp : (ComplexShape.up ℕ).prev (n + 1) = n := (ComplexShape.up ℕ).prev_eq' rfl
    rw [hp]
    let a : D.Cell (n + 1) → ℚ := K.iCycles (n + 1) z
    have hd : D.branches.d (n + 1) a = 0 := by
      have h := cycle_d D.branches.ordinary (n + 1) (n + 2) z
      rw [ordinary_d] at h
      exact h
    have h := D.homotopy a
    rw [hd, map_zero] at h
    refine ⟨D.operate (operator n) a, ?_⟩
    change K.d n (n + 1) _ = _
    unfold K
    rw [ordinary_d]
    exact (sub_eq_zero.mp h.symm).symm

/-- On any tuple diagram, ordinary and signed cochains give canonically
isomorphic cohomology in all degrees. -/
def signedIso (n : ℕ) :
    D.branches.cochains.homology n ≅ D.branches.ordinary.homology n where
  hom := homologyMap D.branches.inclusion n
  inv := homologyMap D.branches.projection n
  hom_inv_id := by
    rw [← homologyMap_comp, inclusion_projection, homologyMap_id]
  inv_hom_id := by
    rw [← homologyMap_comp, D.average_homology]

/-- Including alternating functions computes ordinary cohomology. -/
theorem quasiIso_inclusion : QuasiIso D.branches.inclusion where
  quasiIsoAt n := by
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (D.signedIso n).isIso_hom

end TupleDiagram

end StackMHS.Boundary
