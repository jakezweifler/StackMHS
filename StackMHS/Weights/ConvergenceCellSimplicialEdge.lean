module

public import StackMHS.Weights.ConvergenceCellSimplicialBounds
public import StackMHS.Hodge.CellExact

/-!
# The upper weight grades and restriction between simplicial truncations

The relative group contributed by level p has weights at most 2(i−p)
in degree i. Thus after taking either of the top two grades in degree n,
the restriction adding level p is monic for p ≥ 1 and invertible for p ≥ 2.
This argument uses neither smoothness nor projectivity, and works for
arbitrary integer cohomological degrees.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open MHSCat

variable {K : Type} [Field K] [Geo.Mixed] {i w : ℤ} (s : K →+* ℂ)
  {X : SimplicialObject (SchFT K)} (Y : SimplicialObject (SchFT K))

/-- The interval comparison without indexing the spectral sequence. -/
def pieceIso (p : ℕ) (i : ℤ) :
    MHSCat.of (cellMHS (layer Y p) s i) ≅ MHSCat.of (cellMHS (piece Y p) s i) :=
  let f := MHSCat.ofHom (cellPull s i (pieceProjection Y p))
  have := MHSCat.isIso_of_bijective f (qiso_pieceProjection (CellTower.cochains s) Y p i)
  asIso f

/-- Cohomology of the relative interval, in any integer degree. -/
def pieceLevelIso (p : ℕ) {q : ℤ} (h : (p : ℤ) + q = i) :
    (schemeFunctor s q).obj (op (Y _⦋p⦌)) ≅ MHSCat.of (cellMHS (piece Y p) s i) :=
  (cellShiftIso s _ h).symm ≪≫ pieceIso s Y p i

theorem isZero_grWeight_piece (p : ℕ) (hw : 2 * (i - p) < w) :
    IsZero ((grWeight w).obj (MHSCat.of (cellMHS (piece Y p) s i))) := by
  have hz : IsZero ((grWeight w).obj ((schemeFunctor s (i - p)).obj (op (Y _⦋p⦌)))) := by
    rw [isZero_grWeight_iff]
    exact (scheme_upper s (i - p) (Y _⦋p⦌) _ (by omega)).trans
      (scheme_upper s (i - p) (Y _⦋p⦌) _ (by omega)).symm
  exact hz.of_iso ((grWeight w).mapIso (pieceLevelIso s Y p
    (show (p : ℤ) + (i - p) = i by omega)).symm)

/-- Restriction on the indicated weight grade from j levels to k levels. -/
abbrev gradedRestriction (i w : ℤ) {k j : ℕ} (h : k ≤ j) :=
  (grWeight w).map ((cellFunctor s i).map (inc Y h).op)

theorem gradedRestriction_comp {k j l : ℕ} (h : k ≤ j) (g : j ≤ l) :
    gradedRestriction s Y i w g ≫ gradedRestriction s Y i w h =
      gradedRestriction s Y i w (h.trans g) := by
  unfold gradedRestriction
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, inc_comp]

/-- Monicity once the grade is above the bound on Hⁱ of the new piece. -/
theorem mono_gradedRestriction_step (p : ℕ) (hw : 2 * (i - p) < w) :
    Mono (gradedRestriction s Y i w (Nat.le_succ p)) :=
  ((coneMiddle_exact s (inc Y (Nat.le_succ p)) i).map (grWeight w)).mono_g
    ((isZero_grWeight_piece s Y p hw).eq_of_src _ _)

/-- Surjectivity once the grade is above the bound on Hⁱ⁺¹ of the new piece. -/
theorem epi_gradedRestriction_step (p : ℕ) (hw : 2 * (i + 1 - p) < w) :
    Epi (gradedRestriction s Y i w (Nat.le_succ p)) :=
  ((coneRight_exact s (inc Y (Nat.le_succ p)) i rfl).map (grWeight w)).epi_f
    ((isZero_grWeight_piece s Y p hw).eq_of_tgt _ _)

/-- Stabilization after taking a weight grade. -/
theorem isIso_gradedRestriction {k j : ℕ} (h : k ≤ j) (hw : 2 * (i + 1 - k) < w) :
    IsIso (gradedRestriction s Y i w h) := by
  induction h with
  | refl =>
    simp only [gradedRestriction, inc_refl, op_id]
    infer_instance
  | @step j h ih =>
    have hle : k ≤ j := h
    have hm : Mono (gradedRestriction s Y i w (Nat.le_succ j)) :=
      mono_gradedRestriction_step s Y _ (by omega)
    have he : Epi (gradedRestriction s Y i w (Nat.le_succ j)) :=
      epi_gradedRestriction_step s Y _ (by omega)
    have : IsIso (gradedRestriction s Y i w (Nat.le_succ j)) := isIso_of_mono_of_epi _
    rw [← gradedRestriction_comp s Y h (Nat.le_succ j)]
    infer_instance

section Initial

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx) (Z : SimplicialObject C)

omit [Geo.Mixed] in
theorem projection_zero :
    projection Z 0 ≫ (Cell.single (Z _⦋0⦌)).shiftZeroIso.hom = (zeroIso Z).inv := by
  have h : (zeroIso Z).hom ≫ projection Z 0 = (Cell.single (Z _⦋0⦌)).shiftZeroIso.inv := by
    apply Cell.Hom.ext
    intro a b
    cases a
    cases b
    rw [(zeroIso_hom_row Z).comp_entry]
    erw [ZArrow.id_comp]
    change ZArrow.delta (obj 0 Z).X (Fin.last 0) (Fin.last 0) =
      ZArrow.delta (Cell.single (Z _⦋0⦌)).X () ()
    simp
  rw [← cancel_epi (zeroIso Z).hom, ← Category.assoc, h, Iso.inv_hom_id, Iso.hom_inv_id]

omit [Geo.Mixed] in
theorem inCone_pieceProjection_zero (x : ((Cell.single (Z _⦋0⦌)).coh P).H i) :
    (Cell.pull P (Cell.inCone (inc Z (Nat.le_succ 0)))).H i
      ((Cell.pull P (pieceProjection Z 0)).H i
        (((Cell.single (Z _⦋0⦌)).HShift P (zero_add i)).symm x)) =
    (Cell.pull P (zeroIso Z).inv).H i x := by
  erw [← AddMonoidHom.comp_apply ((Cell.pull P (Cell.inCone (inc Z (Nat.le_succ 0)))).H i),
    ← Cx.comp_H, ← Cell.pull_comp, Cell.inCone_desc, ← projection_zero,
    Cell.pull_comp, Cx.comp_H, AddMonoidHom.comp_apply]
  exact congrArg _ (((Cell.single (Z _⦋0⦌)).HShift P (zero_add i)).eq_symm_apply.mpr
    (Cell.HShift_zero P x)).symm

end Initial

/-- Transport the connecting morphism for the first two levels back
to the cohomology of the corresponding schemes. -/
theorem delta_first (n : ℕ) :
    (cellFunctor s n).map (zeroIso Y).inv.op ≫
        MHSCat.ofHom (cellDelta s n (inc Y (Nat.le_succ 1)) rfl) =
      (row s Y n).d 0 1 ≫
        (pieceLevelIso s Y 1 (show ((1 : ℕ) : ℤ) + n = n + (1 : ℤ) by omega)).hom := by
  let P := CellTower.cochains s
  refine Eq.trans ?_ (congrArg (fun f => f ≫ (pieceLevelIso s Y 1
    (show ((1 : ℕ) : ℤ) + n = n + (1 : ℤ) by omega)).hom) (row_d_boundary s Y 0 n).symm)
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := connecting_piece P Y 0 (show ((0 : ℕ) : ℤ) + n = n by omega) rfl x
  unfold CellTower.connecting at hx
  rw [AddMonoidHom.comp_apply] at hx
  erw [inCone_pieceProjection_zero] at hx
  refine Eq.trans hx ?_
  exact congrArg (Cell.pullB (Sp.pt s) ℚ (n + 1) (pieceProjection Y 1))
    (cellShiftIso_inv_apply s _ (show ((1 : ℕ) : ℤ) + n = n + (1 : ℤ) by omega)
      (Cell.pullB (Sp.pt s) ℚ n (Cell.singleZ (boundary Y 1 0)) x)).symm

end StackMHS.Weights.SimplicialTower
