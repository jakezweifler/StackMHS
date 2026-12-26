module

public import StackMHS.Boundary.Chains
public import Mathlib.Data.Fintype.EquivFin

/-!
# Augmented graphs as symmetric Δ-complexes

The two orderings of each edge give the ordered two-branch cells. Taking
signed coinvariants leaves one oriented generator per edge. Multiple edges
and loops are allowed, and the vertices are augmented over a set of ambient
components. The two cochain differentials are pullback from the base and
the incidence map (value at target minus value at source).
-/

@[expose] public noncomputable section

open Equiv

universe u

namespace StackMHS.Boundary

/-- An oriented graph, with every component mapped to a point of the base. -/
structure AugmentedGraph where
  Base : Type u
  Vertex : Type u
  Edge : Type u
  aug : Vertex → Base
  src : Edge → Vertex
  tgt : Edge → Vertex
  over (e : Edge) : aug (src e) = aug (tgt e)

namespace AugmentedGraph

open Branches

variable (G : AugmentedGraph.{u})

/-- Ordered cells in augmented degrees zero, one and two. -/
def Cell : ℕ → Type u
  | 0 => G.Base
  | 1 => G.Vertex
  | 2 => G.Edge × (Fin 2 ↪ Fin 2)
  | _ + 3 => PEmpty

/-- The initial label is the source and the final label is the target. -/
def endpoint (e : G.Edge) (i : Fin 2) : G.Vertex :=
  if i = 0 then G.src e else G.tgt e

theorem endpoint_aug (e : G.Edge) (i : Fin 2) :
    G.aug (G.endpoint e i) = G.aug (G.src e) := by
  unfold endpoint
  split
  · rfl
  · exact (G.over e).symm

/-- Keep only the chosen labels, in their prescribed order. -/
def pull {m n : ℕ} (f : Fin m ↪ Fin n) : G.Cell n → G.Cell m := by
  match m, n with
  | 0, 0 => exact id
  | 0, 1 => exact G.aug
  | 0, 2 => exact fun x => G.aug (G.src x.1)
  | 1, 1 => exact id
  | 1, 2 => exact fun x => G.endpoint x.1 (x.2 (f 0))
  | 2, 2 => exact fun x => (x.1, f.trans x.2)
  | _, _ + 3 => exact fun x => nomatch x
  | _ + 1, 0 => exact Fin.elim0 (f 0)
  | k + 2, 1 =>
    have : k + 2 ≤ 1 := by simpa using Fintype.card_le_of_embedding f
    omega
  | k + 3, 2 =>
    have : k + 3 ≤ 2 := by simpa using Fintype.card_le_of_embedding f
    omega

theorem pull_refl {n : ℕ} (x : G.Cell n) : G.pull (Function.Embedding.refl _) x = x := by
  match n with
  | 0 | 1 | 2 => rfl
  | _ + 3 => exact nomatch x

theorem pull_trans {l m n : ℕ} (f : Fin l ↪ Fin m) (g : Fin m ↪ Fin n) (x : G.Cell n) :
    G.pull f (G.pull g x) = G.pull (f.trans g) x := by
  have hl : l ≤ m := by simpa using Fintype.card_le_of_embedding f
  have hm : m ≤ n := by simpa using Fintype.card_le_of_embedding g
  match n with
  | 0 | 1 => interval_cases m <;> interval_cases l <;> rfl
  | 2 =>
    interval_cases m <;> interval_cases l <;> try rfl
    · exact G.endpoint_aug _ _
    · change G.endpoint x.1 (x.2 (g 0)) = G.endpoint x.1 (x.2 (g (f 0)))
      rw [Subsingleton.elim (f 0) 0]
  | _ + 3 => exact nomatch x

/-- The corresponding symmetric Δ-complex. -/
def branches : Branches.{u} where
  Cell := G.Cell
  pull := G.pull
  pull_refl := G.pull_refl
  pull_trans := G.pull_trans

/-- The ordering representing the chosen orientation of an edge. -/
def edge (e : G.Edge) : G.branches.Cell 2 := (e, Function.Embedding.refl _)

@[simp] theorem edge_source (e : G.Edge) : G.branches.face 1 (G.edge e) = G.src e := rfl

@[simp] theorem edge_target (e : G.Edge) : G.branches.face 0 (G.edge e) = G.tgt e := rfl

@[simp] theorem augmentation (x : G.Vertex) : G.branches.face (0 : Fin 1) x = G.aug x := rfl

instance noHigherCells (n : ℕ) : IsEmpty (G.branches.Cell (n + 3)) := ⟨fun x => nomatch x⟩

theorem finite_cells [Finite G.Base] [Finite G.Vertex] [Finite G.Edge]
    (n : ℕ) : Finite (G.branches.Cell n) := by
  match n with
  | 0 => exact inferInstanceAs (Finite G.Base)
  | 1 => exact inferInstanceAs (Finite G.Vertex)
  | 2 => exact inferInstanceAs (Finite (G.Edge × (Fin 2 ↪ Fin 2)))
  | _ + 3 => infer_instance

/-- In degree zero there is no sign condition. -/
def atBase : G.branches.alternating 0 ≃ₗ[ℚ] (G.Base → ℚ) where
  toFun a := a.val
  invFun f := ⟨f, by rw [alternating_eq_top _ (by decide)]; exact Submodule.mem_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Likewise the vertex cochains are arbitrary functions on the vertices. -/
def atVertex : G.branches.alternating 1 ≃ₗ[ℚ] (G.Vertex → ℚ) where
  toFun a := a.val
  invFun f := ⟨f, by rw [alternating_eq_top _ (by decide)]; exact Submodule.mem_top⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Permutation taking the chosen ordering to the given ordered edge. -/
def order (x : G.branches.Cell 2) : Perm (Fin 2) :=
  x.2.equivOfFiniteSelfEmbedding.symm

@[simp] theorem order_edge (e : G.Edge) : G.order (G.edge e) = 1 := by
  apply inv_injective
  exact Equiv.ext fun _ => rfl

theorem order_relabel (σ : Perm (Fin 2)) (x : G.branches.Cell 2) :
    G.order (G.branches.relabel σ x) = σ * G.order x := by
  apply inv_injective
  exact Equiv.ext fun _ => rfl

@[simp] theorem relabel_edge (x : G.branches.Cell 2) :
    G.branches.relabel (G.order x) (G.edge x.1) = x := rfl

/-- Every alternating edge cochain is uniquely determined by its value on
the chosen orientation of each edge. -/
def atEdge : G.branches.alternating 2 ≃ₗ[ℚ] (G.Edge → ℚ) where
  toFun a e := a.val (G.edge e)
  invFun f := ⟨fun x => permSign (G.order x) * f x.1, by
    intro σ x
    simp only [G.order_relabel σ x, permSign_mul, mul_assoc]
    rfl⟩
  left_inv a := Subtype.ext (funext fun x => (a.property (G.order x) (G.edge x.1)).symm)
  right_inv f := by
    funext e
    change permSign (G.order (G.edge e)) * f e = f e
    rw [order_edge, permSign_one, one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coboundary_base (a : G.branches.alternating 0) (x : G.Vertex) :
    G.atVertex (G.branches.coboundary 0 a) x = G.atBase a (G.aug x) := by
  change (G.branches.coboundary 0 a).val x = a.val (G.aug x)
  refine (G.branches.coboundary_apply a x).trans ?_
  rw [Fin.sum_univ_one]
  change (-1 : ℚ) ^ 0 * a.val (G.aug x) = _
  rw [pow_zero, one_mul]

@[simp] theorem coboundary_vertex (a : G.branches.alternating 1) (e : G.Edge) :
    G.atEdge (G.branches.coboundary 1 a) e = G.atVertex a (G.tgt e) - G.atVertex a (G.src e) := by
  change (G.branches.coboundary 1 a).val (G.edge e) = a.val (G.tgt e) - a.val (G.src e)
  rw [coboundary_apply, Fin.sum_univ_two]
  change (-1 : ℚ) ^ 0 * a.val (G.tgt e) + (-1 : ℚ) ^ 1 * a.val (G.src e) = _
  rw [pow_zero, one_mul, pow_one, neg_one_mul, sub_eq_add_neg]

theorem higher_zero (n : ℕ) (a : G.branches.alternating (n + 3)) : a = 0 :=
  Subtype.ext (funext fun x => isEmptyElim x)

theorem higher_homology_zero (n : ℕ) (a : G.branches.cochains.homology (n + 3)) : a = 0 := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective _ _ a
  apply (homologyπ_eq_zero_iff _ _ _).mpr
  rw [G.higher_zero n (G.branches.cochains.iCycles (n + 3) z)]
  exact Submodule.zero_mem _

end AugmentedGraph

end StackMHS.Boundary
