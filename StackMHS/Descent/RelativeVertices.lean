module

public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy

/-!
# Simplicial maps determined by relative vertices

A simplex above a given simplex of the base is uniquely specified by lifts
of all of its vertices. This is the relative zero-coskeleton property.
It implies that any two simplicial lifts are homotopic. We construct the
homotopy by changing from the first lift to the second between two copies
of a repeated vertex, without a product or a terminal object in the category.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe v u

namespace StackMHS.Descent.RelativeVertices

variable {C : Type u} [Category.{v} C] {A X Y : SimplicialObject C}

/-- Projection of a simplex to its i-th vertex. -/
def vertex (X : SimplicialObject C) {n : ℕ} (i : Fin (n + 1)) : X _⦋n⦌ ⟶ X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op

@[reassoc]
theorem map_vertex (X : SimplicialObject C) {n m : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (i : Fin (m + 1)) :
    X.map g.op ≫ vertex X i = vertex X (n := n) (g.toOrderHom i) := by
  unfold vertex
  rw [← X.map_comp, ← op_comp, SimplexCategory.const_comp]

@[reassoc]
theorem vertex_naturality (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 1)) :
    vertex X i ≫ f.app (op ⦋0⦌) = f.app (op ⦋n⦌) ≫ vertex Y i :=
  f.naturality _

/-- The relative zero-coskeleton condition, in terms of generalized points. -/
def Lifts (f : X ⟶ Y) : Prop :=
  ∀ (n : ℕ) (T : C) (y : T ⟶ Y _⦋n⦌) (v : Fin (n + 1) → (T ⟶ X _⦋0⦌)),
    (∀ i, v i ≫ f.app (op ⦋0⦌) = y ≫ vertex Y i) →
    ∃! x : T ⟶ X _⦋n⦌, x ≫ f.app (op ⦋n⦌) = y ∧ ∀ i, x ≫ vertex X i = v i

variable {f : X ⟶ Y} (hf : Lifts f)

theorem Lifts.ext (hf : Lifts f) {n : ℕ} {T : C} {x x' : T ⟶ X _⦋n⦌}
    (h : x ≫ f.app (op ⦋n⦌) = x' ≫ f.app (op ⦋n⦌))
    (hv : ∀ i, x ≫ vertex X i = x' ≫ vertex X i) : x = x' := by
  apply (hf n T (x' ≫ f.app _) (fun i => x' ≫ vertex X i) (fun i => by
    rw [Category.assoc, vertex_naturality, Category.assoc])).unique
  · exact ⟨h, hv⟩
  · exact ⟨rfl, fun i => rfl⟩

open SimplicialObject

variable {a b : A ⟶ X} (hab : a ≫ f = b ≫ f)

private def labels (a b : A ⟶ X) {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :=
  if k ≤ i.castSucc then (Homotopy.refl a).h i ≫ vertex X k
    else (Homotopy.refl b).h i ≫ vertex X k

private theorem refl_app (a : A ⟶ X) (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 1)) :
    (Homotopy.refl a).h i ≫ f.app (op ⦋n + 1⦌) = (Homotopy.refl (a ≫ f)).h i :=
  Category.assoc _ _ _

include hf hab in
private theorem exists_step {n : ℕ} (i : Fin (n + 1)) :
    ∃! h : A _⦋n⦌ ⟶ X _⦋n + 1⦌,
      h ≫ f.app (op ⦋n + 1⦌) = (Homotopy.refl (a ≫ f)).h i ∧
      ∀ k, h ≫ vertex X k = labels a b i k := by
  apply hf
  intro k
  unfold labels
  split <;> rw [Category.assoc, vertex_naturality, ← Category.assoc, refl_app]
  rw [hab]

private def step (hf : Lifts f) (hab : a ≫ f = b ≫ f) {n : ℕ} (i : Fin (n + 1)) :=
  (exists_step hf hab i).exists.choose

include hf hab in
private theorem step_app {n : ℕ} (i : Fin (n + 1)) :
    step hf hab i ≫ f.app (op ⦋n + 1⦌) = (Homotopy.refl (a ≫ f)).h i :=
  (exists_step hf hab i).exists.choose_spec.1

include hf hab in
private theorem step_δ {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) (k : Fin (n + 1)) :
    step hf hab i ≫ X.δ j ≫ vertex X k =
      if j.succAbove k ≤ i.castSucc then (Homotopy.refl a).h i ≫ X.δ j ≫ vertex X k
      else (Homotopy.refl b).h i ≫ X.δ j ≫ vertex X k := by
  unfold SimplicialObject.δ
  rw [map_vertex]
  exact (exists_step hf hab i).exists.choose_spec.2 _

include hf hab in
private theorem step_σ {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) (k : Fin (n + 3)) :
    step hf hab i ≫ X.σ j ≫ vertex X k =
      if j.predAbove k ≤ i.castSucc then (Homotopy.refl a).h i ≫ X.σ j ≫ vertex X k
      else (Homotopy.refl b).h i ≫ X.σ j ≫ vertex X k := by
  unfold SimplicialObject.σ
  rw [map_vertex]
  exact (exists_step hf hab i).exists.choose_spec.2 _

include hf hab in
private theorem step_vertex {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    step hf hab i ≫ vertex X k = labels a b i k :=
  (exists_step hf hab i).exists.choose_spec.2 _

/-- Any two simplicial lifts of the same map are homotopic. -/
private def makeHomotopy (hf : Lifts f) (hab : a ≫ f = b ≫ f) : Homotopy a b where
  h i := step hf hab i
  h_zero_comp_δ_zero n := by
    apply hf.ext
    · rw [Category.assoc, δ_naturality, ← Category.assoc, step_app,
        Homotopy.h_zero_comp_δ_zero, hab]
      rfl
    · intro k
      rw [Category.assoc, step_δ, ite_eq_right, Homotopy.h_zero_comp_δ_zero_assoc]
      rw [Fin.succAbove_zero_apply]
      simp
  h_last_comp_δ_last n := by
    apply hf.ext
    · rw [Category.assoc, δ_naturality, ← Category.assoc, step_app,
        Homotopy.h_last_comp_δ_last]
      rfl
    · intro k
      rw [Category.assoc, step_δ, ite_eq_left, Homotopy.h_last_comp_δ_last_assoc]
      rw [Fin.succAbove_last_apply]
      exact Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last k)
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    apply hf.ext
    · rw [Category.assoc, δ_naturality, ← Category.assoc, step_app,
        Homotopy.h_succ_comp_δ_castSucc_of_lt _ _ _ hij, Category.assoc, step_app]
    · intro k
      rw [Category.assoc, step_δ, Category.assoc, step_vertex, labels]
      have hk : i.castSucc.succAbove k ≤ j.succ.castSucc ↔ k ≤ j.castSucc := by
        unfold Fin.succAbove
        split <;> simp [Fin.le_def, Fin.lt_def, -Fin.val_fin_le, -Fin.val_fin_lt] at *
        omega
      simp only [hk, Homotopy.h_succ_comp_δ_castSucc_of_lt_assoc _ _ _ hij]
      split <;> rfl
  h_succ_comp_δ_castSucc_succ j := by
    apply hf.ext
    · rw [Category.assoc, δ_naturality, ← Category.assoc, step_app,
        Homotopy.h_succ_comp_δ_castSucc_succ, Category.assoc, δ_naturality,
        ← Category.assoc, step_app]
    · intro k
      rw [Category.assoc, step_δ, Category.assoc, step_δ]
      have hk : j.castSucc.succ.succAbove k ≤ j.succ.castSucc ↔
          j.castSucc.succ.succAbove k ≤ j.castSucc.castSucc := by
        unfold Fin.succAbove
        split <;> simp [Fin.le_def, Fin.lt_def, -Fin.val_fin_le, -Fin.val_fin_lt] at * <;> omega
      simp only [hk, Homotopy.h_succ_comp_δ_castSucc_succ_assoc]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    apply hf.ext
    · rw [Category.assoc, δ_naturality, ← Category.assoc, step_app,
        Homotopy.h_castSucc_comp_δ_succ_of_lt _ _ _ hji, Category.assoc, step_app]
    · intro k
      rw [Category.assoc, step_δ, Category.assoc, step_vertex, labels]
      have hk : i.succ.succAbove k ≤ j.castSucc.castSucc ↔ k ≤ j.castSucc := by
        unfold Fin.succAbove
        split <;> simp [Fin.le_def, Fin.lt_def, -Fin.val_fin_le, -Fin.val_fin_lt] at *
        omega
      simp only [hk, Homotopy.h_castSucc_comp_δ_succ_of_lt_assoc _ _ _ hji]
      split <;> rfl
  h_comp_σ_castSucc_of_le i j hij := by
    apply hf.ext
    · rw [Category.assoc, σ_naturality, ← Category.assoc, step_app,
        Homotopy.h_comp_σ_castSucc_of_le _ _ _ hij, Category.assoc, step_app]
    · intro k
      rw [Category.assoc, step_σ, Category.assoc, step_vertex, labels]
      have hk : i.castSucc.predAbove k ≤ j.castSucc ↔ k ≤ j.succ.castSucc := by
        unfold Fin.predAbove
        split <;> rename_i h <;> have h₂ := h <;>
          simp [Fin.le_def, Fin.lt_def, -Fin.val_fin_le, -Fin.val_fin_lt] at *
        omega
      simp only [hk, Homotopy.h_comp_σ_castSucc_of_le_assoc _ _ _ hij]
      split <;> rfl
  h_comp_σ_succ_of_lt i j hji := by
    apply hf.ext
    · rw [Category.assoc, σ_naturality, ← Category.assoc, step_app,
        Homotopy.h_comp_σ_succ_of_lt _ _ _ hji, Category.assoc, step_app]
    · intro k
      rw [Category.assoc, step_σ, Category.assoc, step_vertex, labels]
      have hk : i.succ.predAbove k ≤ j.castSucc ↔ k ≤ j.castSucc.castSucc := by
        unfold Fin.predAbove
        split <;> rename_i h <;> have h₂ := h <;>
          simp [Fin.le_def, Fin.lt_def, -Fin.val_fin_le, -Fin.val_fin_lt] at *
        omega
      simp only [hk, Homotopy.h_comp_σ_succ_of_lt_assoc _ _ _ hji]
      split <;> rfl

/-- Any two simplicial lifts of the same map are homotopic. -/
theorem Lifts.homotopic (hf : Lifts f) (hab : a ≫ f = b ≫ f) : Nonempty (Homotopy a b) :=
  ⟨makeHomotopy hf hab⟩

end StackMHS.Descent.RelativeVertices
