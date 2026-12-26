module

public import StackMHS.Descent.Stabilization
public import StackMHS.Betti.Cell.CohOps
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy

/-!
# Homotopy invariance of stabilized cochains

A homotopy on formal complexes is a matrix supported one degree above the
diagonal. Its pullback is a cochain homotopy on the total complex, since
the two vertical differentials cancel by the totalization sign. A homotopy
of simplicial maps needs one extra level in the target. We use the proven
restriction isomorphism to remove that level after taking cohomology.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open scoped Simplicial

universe u v w
namespace StackMHS.Descent

variable {C : Type u} [Category.{v} C]

/-- Chain homotopy of formal complexes, using their homological grading.
A matrix goes from a source row to a target column. -/
structure CellHomotopy {A B : Cell C} (f g : A ⟶ B) where
  s : ∀ i j, A.X i ⟶ℤ B.X j
  degree : ∀ i j, A.deg i + 1 ≠ B.deg j → s i j = 0
  equation : ∀ i k,
    (∑ j, ZArrow.comp (s i j) (B.d j k)) + (∑ j, ZArrow.comp (A.d i j) (s j k)) =
      f.f i k - g.f i k

namespace CellHomotopy

variable {A B : Cell C} {f g : A ⟶ B} (H : CellHomotopy f g) (P : Cᵒᵖ ⥤ Cx.{w})

open Cell.Cochain

/-- The degree −1 operator on total cochains. -/
def operator (a : ℤ) : (B.coh P).E a →+ (A.coh P).E (a - 1) :=
  mat H.s (fun i j _ => H.degree i j (by omega))

theorem val_operator {a : ℤ} (x : (B.coh P).E a) (k q) :
    (H.operator P a x).val k q =
      ∑ l, (ZArrow.act P (H.s k l)).f q (x.val l q) := rfl

theorem vert_operator {i j : ℤ} (h : i + 1 = j) (x : (B.coh P).E i) :
    vert (show i - 1 + 1 = j - 1 by omega) (H.operator P i x) =
      -H.operator P j (vert h x) := by
  unfold operator
  convert vert_mat h (show i - 1 + 1 = j - 1 by omega) H.s
    (fun k l _ => H.degree k l (by omega)) (fun k l _ => H.degree k l (by omega)) x using 1
  rw [show i - 1 - i = -1 by omega, Cx.sign_neg, Cx.sign_one, neg_one_smul]

theorem horiz_operator {i j : ℤ} (h : i + 1 = j) (x : (B.coh P).E i) :
    H.operator P j (horiz h x) +
      (show (A.coh P).E (j - 1) from
        horiz (show i - 1 + 1 = j - 1 by omega) (H.operator P i x)) =
        (A.coh P).reindex (by omega) ((Cell.pull P f).f i x - (Cell.pull P g).f i x) := by
  apply Cell.coh_ext
  intro k q
  rw [Cell.val_add, Cell.val_reindex, Cell.val_sub, Cell.val_pull, Cell.val_pull]
  rw [val_operator]
  simp only [horiz, val_mat, val_operator]
  rw [← ZArrow.act_mat, ← ZArrow.act_mat, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e := congrArg (fun a => (ZArrow.act P a).f q (x.val l q)) (H.equation k l)
  rw [map_add, map_sub] at e
  exact e

/-- Pullback along homotopic formal maps gives homotopic total cochain maps. -/
def pull : Cx.Homotopy (Cell.pull P f) (Cell.pull P g) where
  s := H.operator P
  s_d {i j} h x := by
    change H.operator P j (horiz h x + vert h x) = _ -
      (show (A.coh P).E (j - 1) from horiz (show i - 1 + 1 = j - 1 by omega) (H.operator P i x) +
      vert (show i - 1 + 1 = j - 1 by omega) (H.operator P i x))
    rw [map_add, H.vert_operator P h x, ← H.horiz_operator P h x]
    exact (show ∀ a b c : (A.coh P).E (j - 1), a + b = a + c - (c + -b) by
      intros; abel) _ _ _

end CellHomotopy

namespace SimplicialCell

variable {n : ℕ} {X Y : SimplicialObject C}
    (f g : obj n X ⟶ obj (n + 1) Y)
    (s : ∀ j : ℕ, X _⦋j⦌ ⟶ℤ Y _⦋j+1⦌)

open ZArrow

/-- Degree +1 matrices, truncated in the source at n and in the target at n+1. -/
def stepMatrix (n : ℕ) (i : Fin (n+1)) (j : Fin (n+2)) :
    (obj n X).X i ⟶ℤ (obj (n+1) Y).X j :=
  comp (s i.val) (delta (obj (n+1) Y).X i.succ j)

@[simp] theorem stepMatrix_succ (i : Fin (n+1)) : stepMatrix s n i i.succ = s i.val := by
  rw [stepMatrix, delta_self]
  exact comp_id _

theorem stepMatrix_zero (i : Fin (n+1)) (j : Fin (n+2)) (h : i.val + 1 ≠ j.val) :
    stepMatrix s n i j = 0 := by
  rw [stepMatrix, delta_of_ne _ (show i.succ ≠ j from fun e => h (congrArg Fin.val e)),
    comp_zero]

/-- Construct a homotopy by checking the diagonal entries only. The extra
target level avoids an incorrect identity at the upper truncation boundary. -/
def ofSteps
    (h0 : comp (s 0) (boundary Y 1 0) =
      f.f (0 : Fin (n+1)) (0 : Fin (n+2)) - g.f (0 : Fin (n+1)) (0 : Fin (n+2)))
    (hs : ∀ i : Fin n, comp (s (i.val + 1)) (boundary Y (i.val + 2) (i.val + 1)) +
        comp (boundary X (i.val + 1) i.val) (s i.val) =
          f.f i.succ i.succ.castSucc - g.f i.succ i.succ.castSucc) :
    CellHomotopy f g where
  s := stepMatrix s n
  degree i j h := stepMatrix_zero s i j (by simp only [obj_deg] at h; omega)
  equation i k := by
    change Fin (n + 1) at i
    change Fin (n + 2) at k
    change (∑ j : Fin (n+2), comp (stepMatrix s n i j) ((obj (n+1) Y).d j k)) +
      (∑ j : Fin (n+1), comp ((obj n X).d i j) (stepMatrix s n j k)) = _
    rw [Fintype.sum_eq_single i.succ (fun j hj => by
      rw [stepMatrix_zero _ _ _ (fun e => hj (Fin.ext e.symm)), zero_comp]), stepMatrix_succ]
    by_cases hk : i.val = k.val
    · obtain rfl : k = i.castSucc := Fin.ext hk.symm
      cases i using Fin.cases with
      | zero =>
        rw [Finset.sum_eq_zero (fun j _ => by
          rw [obj_d, boundary_zero _ _ _ (by simp), zero_comp]), add_zero]
        exact h0
      | succ i =>
        rw [Fintype.sum_eq_single i.castSucc (fun j hj => by
          rw [obj_d, boundary_zero X i.succ.val j.val (fun e => hj (Fin.ext (Nat.succ.inj e).symm)),
            zero_comp])]
        have he : i.succ.castSucc = i.castSucc.succ := rfl
        rw [he, stepMatrix_succ]
        exact hs i
    · have h : (obj n X).deg i ≠ (obj (n+1) Y).deg k := by simpa using hk
      rw [f.f_deg _ _ h, g.f_deg _ _ h, sub_self, obj_d,
        boundary_zero _ _ _ (by simp [hk]), comp_zero, zero_add]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : i.val = j.val + 1
      · rw [stepMatrix_zero _ _ _ (hj ▸ hk), comp_zero]
      · rw [obj_d, boundary_zero _ _ _ hj, zero_comp]

end SimplicialCell

namespace SimplicialCell

variable {n : ℕ} {X Y : SimplicialObject C}

/-- Read off a formal arrow from each component of a chain homotopy. -/
def step {φ ψ : alternating X ⟶ alternating Y} (H : Homotopy φ ψ) (i : ℕ) :
    X _⦋i⦌ ⟶ℤ Y _⦋i+1⦌ :=
  Cell.singleEquiv.symm (H.hom i (i+1))

theorem singleZ_step {φ ψ : alternating X ⟶ alternating Y} (H : Homotopy φ ψ) (i : ℕ) :
    Cell.singleZ (step H i) = H.hom i (i+1) :=
  Cell.singleEquiv.apply_symm_apply _

/-- Truncate a chain homotopy on alternating complexes, whenever the
given formal maps agree with its endpoints on the retained levels. -/
def ofChainHomotopy {φ ψ : alternating X ⟶ alternating Y} (H : Homotopy φ ψ)
    (f g : obj n X ⟶ obj (n + 1) Y)
    (hf : ∀ i : Fin (n+1), Cell.singleZ (f.f i i.castSucc) = φ.f i.val)
    (hg : ∀ i : Fin (n+1), Cell.singleZ (g.f i i.castSucc) = ψ.f i.val) :
    CellHomotopy f g := by
  refine ofSteps f g (step H) ?_ ?_
  · apply Cell.singleEquiv.injective
    erw [Cell.singleEquiv_apply, Cell.singleEquiv_apply, Cell.singleZ_comp, Cell.singleZ_sub,
      singleZ_boundary, singleZ_step]
    have he := H.comm 0
    rw [Homotopy.prevD_chainComplex, Homotopy.dNext_zero_chainComplex, zero_add] at he
    erw [hf 0, hg 0]
    exact eq_sub_iff_add_eq.mpr he.symm
  · intro i
    apply Cell.singleEquiv.injective
    rw [Cell.singleEquiv_apply, Cell.singleEquiv_apply, Cell.singleZ_add, Cell.singleZ_comp,
      Cell.singleZ_comp, Cell.singleZ_sub, singleZ_boundary, singleZ_boundary,
      singleZ_step, singleZ_step]
    have he := H.comm (i.val + 1)
    rw [Homotopy.prevD_chainComplex, Homotopy.dNext_succ_chainComplex, add_comm (_ ≫ _) (_ ≫ _)] at he
    erw [hf i.succ, hg i.succ]
    exact eq_sub_iff_add_eq.mpr he.symm

end SimplicialCell

namespace SimplicialCell

open AlgebraicTopology

variable {X Y : SimplicialObject C} {f g : X ⟶ Y}

theorem map_singleZ (f : X ⟶ Y) (n : ℕ) (i : Fin (n+1)) :
    Cell.singleZ ((map n f ≫ incl Y (Nat.le_succ n)).f i i.castSucc) =
      ((alternatingFaceMapComplex (Cell C)).map
        (Functor.whiskerRight f (Cell.singleFunctor C))).f i.val := by
  have he := ((map_row n f i).comp (incl_spot Y (Nat.le_succ n) i).toRow).eq
  erw [ZArrow.comp_id] at he
  exact congrArg Cell.singleZ he

/-- A simplicial homotopy induces a formal chain homotopy to one level
further in the target. -/
def ofSimplicialHomotopy (H : SimplicialObject.Homotopy f g) (n : ℕ) :
    CellHomotopy (map n f ≫ incl Y (Nat.le_succ n))
      (map n g ≫ incl Y (Nat.le_succ n)) :=
  ofChainHomotopy (X := X) (Y := Y)
    ((H.whiskerRight (Cell.singleFunctor C)).toChainHomotopy) _ _
    (map_singleZ f n) (map_singleZ g n)

/-- Homotopy invariance on stabilized total cohomology. It suffices to
assume the lower bound along the target diagram. -/
theorem pullH_homotopy (P : Cᵒᵖ ⥤ Cx.{w}) {n : ℕ} {b a : ℤ}
    (hY : ∀ j : ℕ, (P.obj (op (Y _⦋j⦌))).IsGE b) (ha : a < (n : ℤ) + b)
    (H : SimplicialObject.Homotopy f g) :
    pullH P n a f = pullH P n a g := by
  ext x
  obtain ⟨y, rfl⟩ := (bijective_pull_H P Y hY (Nat.le_succ n) ha).surjective x
  have e := ((ofSimplicialHomotopy H n).pull P).H_eq a
  rw [Cell.pull_comp, Cell.pull_comp, Cx.comp_H, Cx.comp_H] at e
  exact DFunLike.congr_fun e y

theorem stablePull_homotopy (P : Cᵒᵖ ⥤ Cx.{w}) {b : ℤ} (a : ℤ)
    (hY : ∀ j : ℕ, (P.obj (op (Y _⦋j⦌))).IsGE b)
    (H : SimplicialObject.Homotopy f g) :
    stablePull P b a f = stablePull P b a g :=
  pullH_homotopy P hY (stableLevel_le.mp le_rfl) H

end SimplicialCell

end StackMHS.Descent
