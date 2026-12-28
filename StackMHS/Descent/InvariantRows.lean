module

public import StackMHS.Descent.Horizontal
public import StackMHS.Hodge.Cx.Subcomplex

/-!
# Invariant cochains as the edge of a simplicial totalization

With exact positive rows, the kernel of the difference of the two face
pullbacks computes stable cohomology. The contraction is only required
in each horizontal row. It need not commute with the vertical differential.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open scoped Simplicial

universe u v w

namespace StackMHS.Descent.SimplicialCell

variable {C : Type u} [Category.{v} C] (P : Cᵒᵖ ⥤ Cx.{w}) (X : SimplicialObject.Augmented C)
    {a b a' : ℤ} {n : ℕ}

/-- Invariance is an equality of cochains, before taking cohomology. -/
abbrev invariantRows := (horizontal P X 0).ker

theorem mem_invariantRows (x : (column P X 0).E a) :
    x ∈ invariantRows P X a ↔
      (P.map (X.left.δ (0 : Fin 2)).op).f a x = (P.map (X.left.δ (1 : Fin 2)).op).f a x := by
  rw [invariantRows, Cx.Hom.mem_ker, horizontal, boundary_one, map_sub, ZArrow.act_of,
    ZArrow.act_of]
  exact sub_eq_zero

theorem val_d_vertex (h : a+1 = a') (x : (total P X n).E a) :
    ((total P X n).d h x).val (0 : Fin (n+1)) a' =
      (column P X 0).d h (x.val (0 : Fin (n+1)) a) := by
  rw [Cell.val_d' _ _ _ h]
  have hz : ∀ j : Fin (n+1), (obj n X.left).d (0 : Fin (n+1)) j = 0 := by
    intro j
    exact boundary_zero X.left _ _ (Nat.zero_ne_add_one _)
  rw [Finset.sum_eq_zero (fun j _ => by rw [hz, map_zero]; rfl), zero_add]
  simp only [obj_deg, Fin.val_zero, Nat.cast_zero, Cx.sign_zero, one_smul]
  rfl

def atZero (n : ℕ) (z : (column P X 0).E a) : (total P X n).E a :=
  place P X (0 : Fin (n+1)) a (by simp) z

theorem atZero_val (z : (column P X 0).E a) :
    (atZero P X n z).val (0 : Fin (n+1)) a = z :=
  place_self _ _ _ _ _ _

theorem atZero_supp (z : (column P X 0).E a) :
    Supported P X (atZero P X n z) 0 :=
  supported_place P X (0 : Fin (n+1)) _ _ _

theorem atZero_d_supp (h : a + 1 = a') (z : (column P X 0).E a)
    (hz : z ∈ invariantRows P X a) :
    Supported P X ((total P X n).d h (atZero P X n z)) 0 := by
  intro i q hi
  cases i using Fin.cases with
  | zero => exact (lt_irrefl _ hi).elim
  | succ i =>
    obtain _|n := n
    · exact Fin.elim0 i
    by_cases e : i = 0
    · subst i
      by_cases he : q = a
      · subst q
        rw [val_d_next, atZero_supp P X z (0 : Fin (n+1)).succ (a-1) (Nat.zero_lt_succ _),
          map_zero, smul_zero, add_zero]
        change (horizontal P X 0).f a ((atZero P X _ z).val (0 : Fin (n+2)) a) = 0
        rw [atZero_val]
        exact hz
      · exact ((total P X _).d h (atZero P X _ z)).supp _ _ (by simp; omega)
    · exact supported_d P X _ (atZero_supp P X z) h _ q
        (Nat.succ_lt_succ (Nat.pos_of_ne_zero fun hi => e (Fin.ext hi)))

/-- Place a compatible vertex cochain in horizontal degree zero. -/
def fromInvariant (n : ℕ) : (invariantRows P X).cx ⟶ₖ total P X n where
  f a := {
    toFun z := atZero P X n ((invariantRows P X).val z)
    map_zero' := by
      refine eq_of_supported_zero P X (atZero_supp P X _) (supported_zero P X n a 0) ?_
      rw [atZero_val]
      rfl
    map_add' z w := by
      refine eq_of_supported_zero P X (atZero_supp P X _) ?_ ?_
      · intro i q hi
        rw [Cell.val_add, atZero_supp P X _ _ _ hi, atZero_supp P X _ _ _ hi, add_zero]
      · rw [Cell.val_add, atZero_val, atZero_val, atZero_val]
        rfl }
  comm {a a'} h z := by
    refine eq_of_supported_zero P X (atZero_d_supp P X h _ z.property) (atZero_supp P X _) ?_
    change ((total P X n).d h (atZero P X n ((invariantRows P X).val z))).val (0 : Fin (n+1)) a' =
      (atZero P X n ((invariantRows P X).val ((invariantRows P X).cx.d h z))).val (0 : Fin (n+1)) a'
    rw [val_d_vertex, atZero_val, atZero_val]
    rfl

theorem val_fromInvariant (x : (invariantRows P X).cx.E a) :
    ((fromInvariant P X n).f a x).val (0 : Fin (n+1)) a = (invariantRows P X).val x :=
  atZero_val P X _

theorem supported_fromInvariant (x : (invariantRows P X).cx.E a) :
    Supported P X ((fromInvariant P X n).f a x) 0 :=
  atZero_supp P X _

theorem fromInvariant_injective (n : ℕ) (a : ℤ) :
    Function.Injective ((fromInvariant P X n).f a) := by
  intro x y e
  apply (invariantRows P X).val_ext
  rw [← val_fromInvariant P X (n := n), ← val_fromInvariant P X (n := n) y, e]

/-- Reduce modulo boundaries to a cochain supported at the augmentation.
Only the positive horizontal components of the differential must vanish. -/
theorem reduce_to_invariant (hr : PositiveRows P X) (k : ℕ) (hk : k < n)
    (x : (total P X n).E a) (hx : Supported P X x k)
    (hd : Supported P X ((total P X n).d rfl x) 0) :
    ∃ z, (total P X n).Bdry ((fromInvariant P X n).f a z - x) := by
  induction k generalizing x with
  | zero =>
    let z := (invariantRows P X).sub (x.val (0 : Fin (n+1)) a)
      (horizontal_zero P X hk x hx hd a)
    have he : (fromInvariant P X n).f a z = x := by
      apply eq_of_supported_zero P X (supported_fromInvariant P X z) hx
      exact val_fromInvariant P X z
    exact ⟨z, by rw [he, sub_self]; exact Cx.bdry_zero⟩
  | succ k ih =>
    obtain ⟨y, hy⟩ := reduce_step_positive P X hr k hk x hx hd
    obtain ⟨z, hz⟩ := ih (by omega) _ hy (by rw [map_sub, Cx.d_d, sub_zero]; exact hd)
    refine ⟨z, ?_⟩
    rw [sub_sub_eq_add_sub, add_sub_right_comm] at hz
    exact (by simpa using hz.sub (Cx.bdry_d (sub_add_cancel a 1) y))

/-- The strict cutoff inequality ensures the top component vanishes. -/
theorem reduce_invariant_total (hr : PositiveRows P X)
    (hX : ∀ j, (column P X j).IsGE b) (ha : a < (n : ℤ) + b)
    (x : (total P X n).E a) (hd : Supported P X ((total P X n).d rfl x) 0) :
    ∃ z, (total P X n).Bdry ((fromInvariant P X n).f a z - x) := by
  have htop (i : Fin (n+1)) (q : ℤ) (hi : n ≤ i.val) : x.val i q = 0 := by
    by_cases hq : q < b
    · exact (hX i.val q hq).elim _ _
    · exact x.supp i q (show (i.val : ℤ) + q ≠ a by omega)
  cases n with
  | zero =>
    have hx : x = 0 := Cell.coh_ext fun i q => htop i q (Nat.zero_le _)
    exact ⟨0, by rw [map_zero, hx, sub_zero]; exact Cx.bdry_zero⟩
  | succ n => exact reduce_to_invariant P X hr n (Nat.lt_succ_self n) x htop hd

theorem injective_fromInvariant (hr : PositiveRows P X)
    (hX : ∀ j, (column P X j).IsGE b) (ha : a ≤ (n : ℤ) + b) :
    Function.Injective ((fromInvariant P X n).H a) := by
  apply ((fromInvariant P X n).H_inj_iff a).mpr
  rintro x hx ⟨y, hy⟩
  have hd : Supported P X ((total P X n).d rfl y) 0 := by
    have hc : (total P X n).d rfl y =
        (total P X n).reindex (sub_add_cancel a 1).symm ((fromInvariant P X n).f a x) := by
      rw [← hy, Cx.reindex_d]
    rw [hc]
    intro i q hi
    rw [Cell.val_reindex]
    exact supported_fromInvariant P X x i q hi
  obtain ⟨z, hz⟩ := reduce_invariant_total P X hr hX (show a-1 < (n : ℤ)+b by omega) y hd
  have hm := hz.cycle.d_zero (sub_add_cancel a 1)
  rw [map_sub, (fromInvariant P X n).comm, hy, sub_eq_zero] at hm
  exact ⟨z, fromInvariant_injective P X _ _ hm⟩

theorem surjective_fromInvariant (hr : PositiveRows P X)
    (hX : ∀ j, (column P X j).IsGE b) (ha : a < (n : ℤ) + b) :
    Function.Surjective ((fromInvariant P X n).H a) := by
  apply ((fromInvariant P X n).H_surj_iff a).mpr
  intro x hx
  obtain ⟨z, hz⟩ := reduce_invariant_total P X hr hX ha x (by
    rw [hx.d_zero]
    exact supported_zero P X n _ _)
  have hm := hz.cycle.d_zero rfl
  rw [map_sub, (fromInvariant P X n).comm, hx.d_zero, sub_zero] at hm
  exact ⟨z, fromInvariant_injective P X n _ (hm.trans (map_zero _).symm), hz⟩

/-- Exact positive rows compute total cohomology strictly below the cutoff. -/
theorem bijective_fromInvariant (hr : PositiveRows P X)
    (hX : ∀ j, (column P X j).IsGE b) (ha : a < (n : ℤ) + b) :
    Function.Bijective ((fromInvariant P X n).H a) :=
  ⟨injective_fromInvariant P X hr hX ha.le, surjective_fromInvariant P X hr hX ha⟩

theorem horizontal_apply (p : ℕ) (q : ℤ) (x : (column P X p).E q) :
    (horizontal P X p).f q x =
      ∑ i : Fin (p+2), (-1 : ℤ)^i.val • (P.map (X.left.δ i).op).f q x := by
  rw [horizontal, act_boundary_succ, Cx.sum_f, AddMonoidHom.finsetSum_apply]
  rfl

/-- The simplicial contraction identities suffice in each individual cochain degree. -/
theorem positiveRows_of_contraction
    (s : ∀ (p : ℕ) (q : ℤ), (column P X (p+1)).E q →+ (column P X p).E q)
    (first : ∀ (p : ℕ) (q : ℤ) (x : (column P X p).E q),
      s p q ((P.map (X.left.δ 0).op).f q x) = x)
    (later : ∀ {p : ℕ} (i : Fin (p+2)) (q : ℤ) (x : (column P X (p+1)).E q),
      s (p+1) q ((P.map (X.left.δ i.succ).op).f q x) =
        (P.map (X.left.δ i).op).f q (s p q x)) :
    PositiveRows P X := by
  intro p q x hx
  have h : s (p+1) q ((horizontal P X (p+1)).f q x) =
      x - (horizontal P X p).f q (s p q x) := by
    rw [horizontal_apply, horizontal_apply, Fin.sum_univ_succ, map_add, map_sum]
    simp only [Fin.val_zero, pow_zero, one_smul, first, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, map_neg, map_zsmul, later, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  rw [hx, map_zero] at h
  exact ⟨s p q x, (sub_eq_zero.mp h.symm).symm⟩

end StackMHS.Descent.SimplicialCell
