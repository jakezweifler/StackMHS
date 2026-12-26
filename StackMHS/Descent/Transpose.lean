module

public import StackMHS.Descent.Bisimplicial

/-!
# Transposition of bisimplicial complexes

The two signed totalizations are naturally isomorphic. Transposing a
bidegree (i,j) contributes the Koszul sign (−1)^(ij), since the sign on
the internal differential changes when the two directions are exchanged.
The isomorphism acts directly on cells and squares to the identity.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open scoped Simplicial

universe u v

namespace StackMHS.Descent.Bisimplicial

variable {C : Type u} [Category.{v} C]
    (n m : ℕ) (Y : SimplicialObject (SimplicialObject C))

open Totalization (evaluate evaluate_of)
open SimplicialCell (boundary boundary_succ boundary_zero)

/-- Horizontal component of the rectangular differential. -/
abbrev hor (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1)) :=
  Totalization.block (SimplicialCell.functor C m) (SimplicialCell.obj n Y).d ⟨i,j⟩ ⟨k,l⟩

/-- Signed vertical component of the rectangular differential. -/
abbrev ver (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1)) :=
  Totalization.vertical (A := SimplicialCell.obj n Y)
    (SimplicialCell.functor C m) ⟨i,j⟩ ⟨k,l⟩

theorem eval_boundary (a b : ℕ) (j : Fin (m+1)) :
    (evaluate (SimplicialCell.functor C m) (boundary Y a b)).f j j =
      boundary (Y.flip _⦋j.val⦌) a b := by
  by_cases h : a = b + 1
  · subst a
    erw [boundary_succ, boundary_succ, map_sum, Cell.sum_f]
    refine Finset.sum_congr rfl fun r _ => ?_
    erw [map_zsmul, Cell.zsmul_f, evaluate_of]
    exact congrArg _ (SimplicialCell.map_row m (Y.δ r) j).eq
  · erw [boundary_zero _ _ _ h, boundary_zero _ _ _ h, map_zero, Cell.zero_f]
    rfl

theorem hor_diag (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) :
    hor n m Y i j k j = boundary (Y.flip _⦋j.val⦌) i.val k.val :=
  eval_boundary m Y i.val k.val j

theorem hor_off (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1))
    (h : j ≠ l) : hor n m Y i j k l = 0 := by
  apply (evaluate (SimplicialCell.functor C m) (boundary Y i.val k.val)).f_deg j l
  change (j.val : ℤ) ≠ l.val
  omega

theorem ver_diag (i : Fin (n+1)) (j l : Fin (m+1)) :
    ver n m Y i j i l = Cx.sign i.val • boundary (Y _⦋i.val⦌) j.val l.val :=
  Totalization.vertical_self (A := SimplicialCell.obj n Y)
    (SimplicialCell.functor C m) i j l

theorem ver_off (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1))
    (h : i ≠ k) : ver n m Y i j k l = 0 :=
  Totalization.vertical_off (A := SimplicialCell.obj n Y)
    (SimplicialCell.functor C m) h j l

/-- Sign attached to exchanging simplicial degrees i and j. -/
def koszul {n m : ℕ} (i : Fin (n+1)) (j : Fin (m+1)) :=
  Cx.sign ((i.val : ℤ) * j.val)

theorem koszul_comm (i : Fin (n+1)) (j : Fin (m+1)) : koszul i j = koszul j i := by
  unfold koszul
  rw [mul_comm]

@[simp] theorem koszul_square (i : Fin (n+1)) (j : Fin (m+1)) :
    koszul i j * koszul i j = 1 := Cx.sign_mul_self _

theorem transpose_hor (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1)) :
    koszul i j • ver m n Y.flip j i l k = koszul k l • hor n m Y i j k l := by
  by_cases h : j = l
  · subst l
    rw [ver_diag, hor_diag]
    by_cases e : i.val = k.val + 1
    · have hk : koszul i j = koszul k j * Cx.sign j.val := by
        unfold koszul
        rw [e, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Cx.sign_add]
      erw [hk, mul_smul, Cx.sign_smul_sign_smul]
      rfl
    · erw [boundary_zero _ _ _ e, smul_zero]
      let Z := (Y.flip _⦋j.val⦌) _⦋i.val⦌ ⟶ℤ (Y.flip _⦋j.val⦌) _⦋k.val⦌
      change koszul i j • (0 : Z) = koszul k j • (0 : Z)
      simp only [smul_zero]
  · erw [ver_off _ _ _ _ _ _ _ h, hor_off _ _ _ _ _ _ _ h, smul_zero, smul_zero]
    rfl

private theorem switch_smul {A : Type*} [AddCommGroup A] (x y : A) (p q : ℤ)
    (h : Cx.sign p • y = Cx.sign q • x) : Cx.sign p • x = Cx.sign q • y := by
  rw [← Cx.sign_smul_sign_smul q x, ← h, smul_comm (Cx.sign p) (Cx.sign q),
    Cx.sign_smul_sign_smul]

theorem transpose_ver (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1)) :
    koszul i j • hor m n Y.flip j i l k = koszul k l • ver n m Y i j k l := by
  have h := transpose_hor m n Y.flip j i l k
  rw [koszul_comm _ _ j i, koszul_comm _ _ l k] at h
  exact switch_smul _ _ _ _ h

theorem transpose_d (i : Fin (n+1)) (j : Fin (m+1)) (k : Fin (n+1)) (l : Fin (m+1)) :
    koszul i j • (obj m n Y.flip).d ⟨j,i⟩ ⟨l,k⟩ =
      koszul k l • (obj n m Y).d ⟨i,j⟩ ⟨k,l⟩ := by
  rw [Totalization.obj_d, Totalization.obj_d, smul_add, smul_add, add_comm]
  exact congrArg₂ (· + ·) (transpose_hor n m Y i j k l) (transpose_ver n m Y i j k l)

/-- Exchange the two rectangular indices. -/
def swap : (obj n m Y).ι ≃ (obj m n Y.flip).ι where
  toFun i := ⟨i.2,i.1⟩
  invFun j := ⟨j.2,j.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem signed_id_self {A : C} (p : ℤ) :
    comp (Cx.sign p • of (𝟙 A)) (Cx.sign p • of (𝟙 A)) = of (𝟙 A) := by
  rw [zsmul_comp, id_comp, Cx.sign_smul_sign_smul]

/-- Exchange the two simplicial directions with their Koszul signs. -/
def transpose : obj n m Y ≅ obj m n Y.flip :=
  Cell.diagIso (swap n m Y)
    (fun i => koszul i.1 i.2 • of (𝟙 _)) (fun i => koszul i.1 i.2 • of (𝟙 _))
    (fun i => add_comm (i.1.val : ℤ) i.2.val)
    (fun i j => by
      erw [zsmul_comp, id_comp, comp_zsmul, comp_id]
      exact transpose_d n m Y i.1 i.2 j.1 j.2)
    (fun _ => signed_id_self _) (fun _ => signed_id_self _)

theorem transpose_hom_row (i : Fin (n+1)) (j : Fin (m+1)) :
    (transpose n m Y).hom.Row ⟨i,j⟩ ⟨j,i⟩ (koszul i j • of (𝟙 _)) :=
  Cell.diagIso_hom_row ..

theorem transpose_inv_row (i : Fin (n+1)) (j : Fin (m+1)) :
    (transpose n m Y).inv.Row ⟨j,i⟩ ⟨i,j⟩ (koszul i j • of (𝟙 _)) :=
  Cell.diagIso_inv_row (swap n m Y) _ _ _ _ _ _ ⟨i,j⟩

theorem transpose_inv :
    (transpose n m Y).inv = (transpose m n Y.flip).hom := by
  apply Cell.Hom.ext
  rintro ⟨j,i⟩ k
  have h := transpose_hom_row m n Y.flip j i
  rw [koszul_comm _ _ j i] at h
  exact (transpose_inv_row n m Y i j).unique h k

@[simp] theorem transpose_transpose :
    (transpose n m Y).hom ≫ (transpose m n Y.flip).hom = 𝟙 (obj n m Y) := by
  rw [← transpose_inv]
  exact (transpose n m Y).hom_inv_id

theorem transpose_natural {Y Z : SimplicialObject (SimplicialObject C)} (f : Y ⟶ Z) :
    map n m f ≫ (transpose n m Z).hom =
      (transpose n m Y).hom ≫ map m n ((flipFunctor _ _ _).map f) := by
  apply Cell.Hom.ext
  rintro ⟨i,j⟩ k
  have h := (map_row n m f i j).comp (transpose_hom_row n m Z i j)
  have h' := (transpose_hom_row n m Y i j).comp
    (map_row m n ((flipFunctor _ _ _).map f) j i)
  erw [comp_zsmul, comp_id] at h
  erw [zsmul_comp, id_comp] at h'
  exact h.unique h' k

end StackMHS.Descent.Bisimplicial
