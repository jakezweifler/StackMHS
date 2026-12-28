module

public import StackMHS.Descent.Split

/-!
# Descent from row exactness

For an augmented simplicial diagram and a complex of presheaves, assume
the horizontal rows are exact in all simplicial degrees ≥ 0. The kernel
of the augmentation in degree −1 need only be acyclic for the vertical
differential. Under a uniform lower bound on the terms, this suffices for
descent on stabilized total cohomology.

The proof removes the highest nonzero simplicial component one at a time.
Consequently no convergence theorem or infinite total product is needed.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open scoped Simplicial

universe u v w

namespace StackMHS.Descent.SimplicialCell

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Cx.{w}) (X : SimplicialObject.Augmented C)
    {a b a' : ℤ} {n : ℕ}

/-- Cochain complex in horizontal degree j, before totalization. -/
abbrev column (j : ℕ) := P.obj (op (X.left _⦋j⦌))

/-- The horizontal coboundary. -/
def horizontal (j : ℕ) : column P X j ⟶ column P X (j+1) :=
  ZArrow.act P (boundary X.left (j+1) j)

/-- Pullback along the augmentation in horizontal degree −1. -/
def edge : P.obj (op X.right) ⟶ column P X 0 :=
  P.map (X.hom.app (op ⦋0⦌)).op

/-- Exactness at each nonnegative simplicial degree, before totalization. -/
structure RowExact : Prop where
  first : ∀ (q : ℤ) (x : (column P X 0).E q), (horizontal P X 0).f q x = 0 →
    ∃ y, (edge P X).f q y = x
  next : ∀ (j : ℕ) (q : ℤ) (x : (column P X (j+1)).E q),
    (horizontal P X (j+1)).f q x = 0 → ∃ y, (horizontal P X j).f q y = x

/-- Exactness of the vertical complex of base cochains killed on vertices. -/
def EdgeKernelAcyclic : Prop :=
  ∀ {p q : ℤ} (h : p+1 = q) (x : (P.obj (op X.right)).E q),
    (P.obj (op X.right)).Cycle x → (edge P X).f q x = 0 →
      ∃ y, (P.obj (op X.right)).d h y = x ∧ (edge P X).f p y = 0

/-- Total complex at cutoff n. -/
abbrev total (n : ℕ) := (obj n X.left).coh P

/-- The ordinary augmentation into the total complex. -/
def totalMap (n : ℕ) : P.obj (op X.right) ⟶ total P X n :=
  (Cell.cohSingleIso P X.right).inv ≫ Cell.pull P (augmentation X n)

theorem val_totalMap (x : (P.obj (op X.right)).E a) :
    ((totalMap P X n).f a x).val (0 : Fin (n+1)) a = (edge P X).f a x := by
  have h : Cell.Hom.Row (augmentation X n) (0 : Fin (n+1)) () (epsilon X) :=
    ⟨augmentation_zero X n, fun k hk => (hk (Subsingleton.elim (show Unit from k) ())).elim⟩
  change ((Cell.pull P (augmentation X n)).f a ((Cell.cohSingleIso P X.right).inv.f a x)).val _ _ = _
  erw [h.val_pull, Cell.cohSingleIso_inv_apply, epsilon, ZArrow.act_of]
  rfl

/-- Vanishing strictly above a given horizontal degree. -/
def Supported (x : (total P X n).E a) (k : ℕ) : Prop :=
  ∀ (i : Fin (n+1)) (q : ℤ), k < i.val → x.val i q = 0

theorem supported_zero (n : ℕ) (a : ℤ) (k : ℕ) :
    Supported P X (n := n) (0 : (total P X n).E a) k :=
  fun _ _ _ => rfl

theorem supported_totalMap (x : (P.obj (op X.right)).E a) :
    Supported P X ((totalMap P X n).f a x) 0 := by
  intro i q hi
  change ((Cell.pull P (augmentation X n)).f a ((Cell.cohSingleIso P X.right).inv.f a x)).val i q = _
  rw [Cell.val_pull]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hi' : (0 : ℤ) < i.val := by exact_mod_cast hi
  rw [(augmentation X n).f_deg i j (ne_of_gt hi'), map_zero]
  rfl

theorem eq_of_supported_zero {x y : (total P X n).E a} (hx : Supported P X x 0)
    (hy : Supported P X y 0) (h : x.val (0 : Fin (n+1)) a = y.val (0 : Fin (n+1)) a) :
    x = y := by
  apply Cell.coh_ext'
  intro i q hi
  change Fin (n+1) at i
  by_cases e : i = 0
  · subst i
    obtain rfl : q = a := by simpa using hi
    exact h
  · have hi' : 0 < i.val := Nat.pos_of_ne_zero fun hz => e (Fin.ext hz)
    rw [hx i q hi', hy i q hi']

theorem totalMap_eq_zero_iff (x : (P.obj (op X.right)).E a) :
    (totalMap P X n).f a x = 0 ↔ (edge P X).f a x = 0 := by
  constructor
  · intro h
    rw [← val_totalMap P X (n := n), h]
    rfl
  · intro h
    apply eq_of_supported_zero P X (supported_totalMap P X x) (supported_zero P X n a 0)
    rw [val_totalMap, h]
    rfl

theorem val_d_next (h : a + 1 = a') (x : (total P X n).E a) (i : Fin n) (q : ℤ) :
    ((total P X n).d h x).val i.succ q =
      (horizontal P X i.val).f q (x.val i.castSucc q) +
      Cx.sign (i.val + 1) • (column P X (i.val+1)).d (sub_add_cancel q 1)
        (x.val i.succ (q-1)) := by
  rw [Cell.val_d]
  erw [Fintype.sum_eq_single i.castSucc (fun j hj => by
    rw [obj_d, boundary_zero X.left i.succ.val j.val
      (fun e => hj (Fin.ext (Nat.succ.inj e).symm)), map_zero]
    rfl)]
  simp only [obj_deg, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  rfl

theorem horizontal_zero {k : ℕ} (hk : k < n)
    (x : (total P X n).E a) (hx : Supported P X x k)
    (hd : Supported P X ((total P X n).d rfl x) 0) (q : ℤ) :
    (horizontal P X k).f q (x.val ⟨k, by omega⟩ q) = 0 := by
  have h := hd (Fin.succ ⟨k, hk⟩) q (Nat.zero_lt_succ _)
  rw [val_d_next, hx (Fin.succ ⟨k, hk⟩) (q-1) (Nat.lt_succ_self k), map_zero, smul_zero, add_zero] at h
  exact h

open scoped Classical in
/-- A total cochain with just one nonzero component. -/
def place (i : Fin (n+1)) (q : ℤ) (h : (i.val : ℤ) + q = a)
    (z : (column P X i.val).E q) : (total P X n).E a where
  val j r := if e : j = i then
    (by subst j; exact if hr : q = r then (column P X i.val).reindex hr z else 0) else 0
  supp j r hf := by
    split
    · rename_i e
      subst j
      have hq : q ≠ r := fun hr => hf (hr ▸ h)
      exact dite_eq_right hq
    · rfl

theorem place_self (i : Fin (n+1)) (q : ℤ) (h : (i.val : ℤ) + q = a)
    (z : (column P X i.val).E q) :
    (place P X i q h z).val i q = z := by
  simp [place]

theorem supported_place (i : Fin (n+1)) (q : ℤ) (h : (i.val : ℤ) + q = a)
    (z : (column P X i.val).E q) :
    Supported P X (place P X i q h z) i.val := by
  intro k r hk
  have hne : k ≠ i := fun e => (ne_of_gt hk) (congrArg Fin.val e)
  simp [place, hne]

theorem supported_d {k : ℕ} (x : (total P X n).E a) (hx : Supported P X x k)
    (h : a + 1 = a') :
    Supported P X ((total P X n).d h x) (k + 1) := by
  intro j q hj
  cases j using Fin.cases with
  | zero => simp at hj
  | succ i =>
    rw [val_d_next, hx i.castSucc q (by simpa using hj), hx i.succ (q-1) (by omega),
      map_zero, map_zero, smul_zero, add_zero]

/-- Exactness in positive horizontal degrees, with no assumption at the vertices. -/
def PositiveRows : Prop :=
  ∀ (j : ℕ) (q : ℤ) (x : (column P X (j+1)).E q),
    (horizontal P X (j+1)).f q x = 0 → ∃ y, (horizontal P X j).f q y = x

/-- Remove the top component using exactness of that horizontal row. -/
theorem reduce_step_positive (hr : PositiveRows P X) (k : ℕ) (hk : k + 1 < n)
    (x : (total P X n).E a) (hx : Supported P X x (k+1))
    (hd : Supported P X ((total P X n).d rfl x) 0) :
    ∃ y, Supported P X (x - (total P X n).d (sub_add_cancel a 1) y) k := by
  let i : Fin n := ⟨k, by omega⟩
  let q := a - ((k : ℤ) + 1)
  obtain ⟨z, hz⟩ := hr k q _ (horizontal_zero P X hk x hx hd q)
  have h : (i.castSucc.val : ℤ) + q = a - 1 := by simp [q, i]; omega
  let y := place P X i.castSucc q h z
  have hy : Supported P X y k := supported_place P X i.castSucc q h z
  refine ⟨y, ?_⟩
  intro j r hj
  rw [Cell.val_sub]
  by_cases hj' : k+1 < j.val
  · rw [hx j r hj', supported_d P X y hy _ j r hj', sub_zero]
  obtain rfl : j = i.succ := Fin.ext (show j.val = k+1 by omega)
  by_cases er : r = q
  · subst r
    rw [val_d_next, hy i.succ _ (Nat.lt_succ_self _), map_zero, smul_zero, add_zero]
    change _ - (horizontal P X i.val).f q ((place P X i.castSucc q h z).val i.castSucc q) = _
    rw [place_self, sub_eq_zero]
    exact hz.symm
  · have hne : (obj n X.left).deg i.succ + r ≠ a := by simp [i]; unfold q at er; omega
    rw [x.supp _ _ hne, ((total P X n).d (sub_add_cancel a 1) y).supp _ _ hne, sub_zero]

theorem reduce_step (hr : RowExact P X) (k : ℕ) (hk : k + 1 < n)
    (x : (total P X n).E a) (hx : Supported P X x (k+1))
    (hd : Supported P X ((total P X n).d rfl x) 0) :
    ∃ y, Supported P X (x - (total P X n).d (sub_add_cancel a 1) y) k :=
  reduce_step_positive P X hr.next k hk x hx hd

/-- Reduce modulo boundaries to a cochain supported at the augmentation.
Only the positive horizontal components of the differential must vanish. -/
theorem reduce_supported (hr : RowExact P X) (k : ℕ) (hk : k < n)
    (x : (total P X n).E a) (hx : Supported P X x k)
    (hd : Supported P X ((total P X n).d rfl x) 0) :
    ∃ z, (total P X n).Bdry ((totalMap P X n).f a z - x) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨z, hz⟩ := hr.first a _ (horizontal_zero P X hk x hx hd a)
    have he : (totalMap P X n).f a z = x := by
      apply eq_of_supported_zero P X (supported_totalMap P X z) hx
      rw [val_totalMap]
      exact hz
    exact ⟨z, by rw [he, sub_self]; exact Cx.bdry_zero⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := reduce_step P X hr k hk x hx hd
    obtain ⟨z, hz⟩ := ih (by omega) _ hy (by rw [map_sub, Cx.d_d, sub_zero]; exact hd)
    refine ⟨z, ?_⟩
    rw [sub_sub_eq_add_sub, add_sub_right_comm] at hz
    exact (by simpa using hz.sub (Cx.bdry_d (sub_add_cancel a 1) y))

/-- The strict cutoff inequality ensures the top component vanishes. -/
theorem reduce_total (hr : RowExact P X)
    (hX : ∀ j, (column P X j).IsGE b) (ha : a < (n : ℤ) + b)
    (x : (total P X n).E a) (hd : Supported P X ((total P X n).d rfl x) 0) :
    ∃ z, (total P X n).Bdry ((totalMap P X n).f a z - x) := by
  have htop (i : Fin (n+1)) (q : ℤ) (hi : n ≤ i.val) : x.val i q = 0 := by
    by_cases hq : q < b
    · exact (hX i.val q hq).elim _ _
    · exact x.supp i q (show (i.val : ℤ) + q ≠ a by omega)
  cases n with
  | zero =>
    have hx : x = 0 := Cell.coh_ext fun i q => htop i q (Nat.zero_le _)
    exact ⟨0, by rw [map_zero, hx, sub_zero]; exact Cx.bdry_zero⟩
  | succ n => exact reduce_supported P X hr n (Nat.lt_succ_self n) x htop hd

theorem injective_totalMap (hr : RowExact P X) (he : EdgeKernelAcyclic P X)
    (hX : ∀ j, (column P X j).IsGE b) (ha : a ≤ (n : ℤ) + b) :
    Function.Injective ((totalMap P X n).H a) := by
  apply ((totalMap P X n).H_inj_iff a).mpr
  rintro x hx ⟨y, hy⟩
  have hd : Supported P X ((total P X n).d rfl y) 0 := by
    have hc : (total P X n).d rfl y =
        (total P X n).reindex (sub_add_cancel a 1).symm ((totalMap P X n).f a x) := by
      rw [← hy, Cx.reindex_d]
    rw [hc]
    intro i q hi
    rw [Cell.val_reindex]
    exact supported_totalMap P X x i q hi
  obtain ⟨z, hz⟩ := reduce_total P X hr hX (show a-1 < (n : ℤ)+b by omega) y hd
  have hm := hz.cycle.d_zero (sub_add_cancel a 1)
  rw [map_sub, (totalMap P X n).comm, hy, ← map_sub, totalMap_eq_zero_iff] at hm
  obtain ⟨t, ht, _⟩ := he (sub_add_cancel a 1) _ ((Cx.cycle_d _ _).sub hx) hm
  exact ⟨z - t, by rw [map_sub, ht, sub_sub_cancel]⟩

theorem surjective_totalMap (hr : RowExact P X) (he : EdgeKernelAcyclic P X)
    (hX : ∀ j, (column P X j).IsGE b) (ha : a < (n : ℤ) + b) :
    Function.Surjective ((totalMap P X n).H a) := by
  apply ((totalMap P X n).H_surj_iff a).mpr
  intro x hx
  obtain ⟨z, hz⟩ := reduce_total P X hr hX ha x (by
    rw [hx.d_zero]
    exact supported_zero P X n _ _)
  have hm := hz.cycle.d_zero rfl
  rw [map_sub, (totalMap P X n).comm, hx.d_zero, sub_zero, totalMap_eq_zero_iff] at hm
  obtain ⟨t, ht, h0⟩ := he rfl _ (Cx.cycle_d rfl z) hm
  refine ⟨z - t, ?_, ?_⟩
  · unfold Cx.Cycle
    rw [map_sub, ht, sub_self]
  · rw [map_sub, (totalMap_eq_zero_iff P X t).mpr h0, sub_zero]
    exact hz

/-- Row exactness, acyclicity of the base kernel, and the columnwise lower
bound yield descent in all degrees strictly below the cutoff. -/
theorem bijective_totalMap (hr : RowExact P X) (he : EdgeKernelAcyclic P X)
    (hX : ∀ j, (column P X j).IsGE b) (ha : a < (n : ℤ) + b) :
    Function.Bijective ((totalMap P X n).H a) :=
  ⟨injective_totalMap P X hr he hX ha.le, surjective_totalMap P X hr he hX ha⟩

/-- The row criterion on actual singular cochains. -/
theorem bijective_comparisonS (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)
    (hr : RowExact (Betti.via F R) X) (he : EdgeKernelAcyclic (Betti.via F R) X) :
    Function.Bijective (SimplicialBetti.comparisonS F R a X) := by
  have h := bijective_totalMap (Betti.via F R) X hr he
    (SimplicialBetti.via_nonnegative F R X.left)
    (show a < (stableLevel 0 a : ℤ) + 0 from stableLevel_le.mp le_rfl)
  rw [totalMap, Cx.comp_H] at h
  exact h

end StackMHS.Descent.SimplicialCell
