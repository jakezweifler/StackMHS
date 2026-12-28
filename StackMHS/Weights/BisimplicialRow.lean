module

public import StackMHS.Weights.BisimplicialTower
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The first differential for a bisimplicial scheme

Identify the entire retained part of each stable E₁ row, including
the differential, using the alternating coface complex of simplicial
Betti cohomology. The cohomology calculation requires one more column
than the degree of interest.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open OAI.NumberTheory.Transcendence StackMHS.Betti StackMHS.Descent
open scoped Simplicial

namespace StackMHS.Weights.BisimplicialTower

open FiniteTower
open SimplicialTower (count_antitone count_cut count_next)

variable {K : Type} [Field K] [Geo.Mixed] {l : ℕ} (s : K →+* ℂ)
  (Y : SimplicialObject (SimplicialObject (SchFT K))) (m : ℕ)

/-- The outer alternating cochain complex of stable cohomology of the inner rows. -/
abbrev row (q : ℕ) : CochainComplex MHSCat.{0} ℕ :=
  (alternatingCofaceMapComplex _).obj (Y.rightOp ⋙ simplicialFunctor s q)

theorem row_d (p q : ℕ) : (row s Y q).d p (p + 1) =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • (simplicialFunctor s q).map (Y.δ i).op :=
  CochainComplex.of_d (fun n => (Y.rightOp ⋙ simplicialFunctor s q).obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD (Y.rightOp ⋙ simplicialFunctor s q)) p

/-- The still truncated cohomological boundary, directly as a morphism of MHS. -/
abbrev truncatedD (p q : ℕ) :
    (truncatedFunctor s q m).obj (op (Y _⦋p⦌)) ⟶
      (truncatedFunctor s q m).obj (op (Y _⦋p + 1⦌)) :=
  (cellFunctor s q).map (Totalization.evaluate (SimplicialCell.functor (SchFT K) m)
    (SimplicialCell.boundary Y (p + 1) p)).op

theorem truncatedD_eq (p q : ℕ) : truncatedD s Y m p q =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • (truncatedFunctor s q m).map (Y.δ i).op := by
  unfold truncatedD
  rw [SimplicialCell.boundary_succ, map_sum, op_sum, Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Totalization.evaluate_of, op_zsmul, Functor.map_zsmul]
  rfl

theorem truncatedD_stable (p q : ℕ) (hq : q < m) :
    (truncationIso s q (n := m) (by omega)).inv.app (op (Y _⦋p⦌)) ≫ truncatedD s Y m p q =
      (row s Y q).d p (p + 1) ≫
        (truncationIso s q (n := m) (by omega)).inv.app (op (Y _⦋p + 1⦌)) := by
  erw [row_d, truncatedD_eq, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  exact congrArg ((-1 : ℤ) ^ i.val • ·) ((truncationIso s q (n := m) (by omega)).inv.naturality
    (Y.δ i).op).symm

theorem levelIso_inv_apply (p q : ℕ) (hp : p < l)
    (x : (SimplicialCell.obj m (Y _⦋p⦌)).HB (Sp.pt s) ℚ q) :
    (MHSCat.hom (levelIso s Y m p hp q).inv).toLinearMap x =
      Cell.pullB (Sp.pt s) ℚ (p + q) (columnProjection Y m p hp)
        (((SimplicialCell.obj m (Y _⦋p⦌)).shiftB (Sp.pt s) ℚ rfl).symm x) :=
  congrArg (Cell.pullB (Sp.pt s) ℚ (p + q) (columnProjection Y m p hp))
    (cellShiftIso_inv_apply s _ rfl x)

/-- Octahedral connecting map between consecutive columns. -/
abbrev connectingMap (l p q : ℕ) :=
  MHSCat.ofHom ((cellDelta s (p + q)
      (CellTower.transition (tower Y m l) (columnArrow l (p + 1)))
      (show (p : ℤ) + q + 1 = (p + 1 : ℕ) + (q : ℤ) by omega)).comp
    (cellPull s (p + q) (Cell.inCone (CellTower.transition (tower Y m l) (columnArrow l p)))))

theorem levelIso_inv_connecting (p q : ℕ) (hp : p + 1 < l) :
    (levelIso s Y m p (Nat.lt_of_succ_lt hp) q).inv ≫ connectingMap s Y m l p q =
      truncatedD s Y m p q ≫ (levelIso s Y m (p + 1) hp q).inv := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  refine (congrArg (MHSCat.hom (connectingMap s Y m l p q)).toLinearMap
    (levelIso_inv_apply s Y m p q (Nat.lt_of_succ_lt hp) x)).trans ?_
  refine Eq.trans ?_ (levelIso_inv_apply s Y m (p + 1) q hp
    ((MHSCat.hom (truncatedD s Y m p q)).toLinearMap x)).symm
  exact connecting_indexed (SimplicialCell.functor (SchFT K) m) Y (CellTower.cochains s)
    (count_antitone (leOfHom (columnArrow l p)))
    (count_antitone (leOfHom (columnArrow l (p + 1)))) p q
    (count_cut p (by omega)) (count_next p (by omega)) (count_next (p + 1) hp) x

omit [Geo.Mixed] in
private theorem compare_d {D : Type*} [Category* D] {A B C A' B' C' : D}
    (e : A ≅ B) (e' : A' ≅ B') (i : B ≅ C) (i' : B' ≅ C')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} (ha : a = e.hom ≫ b ≫ e'.inv)
    (hb : i.inv ≫ b = c ≫ i'.inv) :
    (e ≪≫ i).inv ≫ a = c ≫ (e' ≪≫ i').inv := by
  rw [ha, Iso.trans_inv, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc,
    ← Category.assoc, hb, Category.assoc]

omit [Geo.Mixed] in
private theorem compare_twice {D : Type*} [Category* D] {A B C A' B' C' : D}
    (e : A ≅ B) (e' : A' ≅ B') (i : B ≅ C) (i' : B' ≅ C')
    {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} (ha : e.inv ≫ a = b ≫ e'.inv)
    (hb : i.inv ≫ b = c ≫ i'.inv) :
    (e ≪≫ i).inv ≫ a = c ≫ (e' ≪≫ i').inv := by
  rw [Iso.trans_inv, Iso.trans_inv, Category.assoc, ha, ← Category.assoc, hb, Category.assoc]

theorem firstTruncated_d (p q : ℕ) (hp : p < l) :
    (firstTruncated s Y m p q hp.le).inv ≫ ((sequence s Y m l).page 1).d (p, q) (p + 1, q) =
      truncatedD s Y m p q ≫ (firstTruncated s Y m (p + 1) q hp).inv := by
  exact compare_d (CellTower.firstPageIso s (tower Y m (l + 1)) (supported s Y m _) p q)
    (CellTower.firstPageIso s (tower Y m (l + 1)) (supported s Y m _) (p + 1) q)
    (levelIso s Y m p (Nat.lt_succ_of_le hp.le) q)
    (levelIso s Y m (p + 1) (Nat.lt_succ_of_le hp) q)
    (CellTower.firstPage_d s (tower Y m (l + 1)) (supported s Y m _) p q)
    (levelIso_inv_connecting s Y m p q (Nat.lt_succ_of_le hp))

/-- The horizontal differential agrees with the alternating pullback
on stable cohomology in the indicated range. -/
@[reassoc]
theorem firstPage_d (p q : ℕ) (hp : p < l) (hq : q < m) :
    (firstPageIso s Y m p q hp.le hq).inv ≫ ((sequence s Y m l).page 1).d (p, q) (p + 1, q) =
      (row s Y q).d p (p + 1) ≫ (firstPageIso s Y m (p + 1) q hp hq).inv := by
  exact compare_twice (firstTruncated s Y m p q hp.le)
    (firstTruncated s Y m (p + 1) q hp)
    ((truncationIso s q (n := m) (by omega)).app (op (Y _⦋p⦌)))
    ((truncationIso s q (n := m) (by omega)).app (op (Y _⦋p + 1⦌)))
    (firstTruncated_d s Y m p q hp) (truncatedD_stable s Y m p q hq)

theorem firstPage_prev_d (p q : ℕ) (hp : p < l) (hq : q < m) :
    (firstPageIso s Y m (p - 1) q (show p - 1 ≤ l by omega) hq).inv ≫
        ((sequence s Y m l).page 1).d (p - 1, q) (p, q) =
      (row s Y q).d (p - 1) p ≫ (firstPageIso s Y m p q hp.le hq).inv := by
  cases p with
  | zero =>
    have h₁ : ((sequence s Y m l).page 1).d (0, q) (0, q) = 0 := by
      apply HomologicalComplex.shape
      intro h
      have : (0 : ℤ) + 1 = 0 := h.1
      omega
    have h₂ : (row s Y q).d 0 0 = 0 := HomologicalComplex.shape _ _ _ (Nat.succ_ne_zero _)
    erw [h₁, h₂, comp_zero, zero_comp]
    rfl
  | succ p => exact firstPage_d s Y m p q (by omega) hq

/-- The actual three-term complexes, including the incoming zero arrow in
column zero, agree strictly below the truncation bound. -/
def rowScIso (p q : ℕ) (hp : p < l) (hq : q < m) :
    (row s Y q).sc' (p - 1) p (p + 1) ≅
      ((sequence s Y m l).page 1).sc' (p - 1, q) (p, q) (p + 1, q) :=
  ShortComplex.isoMk
    (firstPageIso s Y m (p - 1) q (show p - 1 ≤ l by omega) hq).symm
    (firstPageIso s Y m p q hp.le hq).symm
    (firstPageIso s Y m (p + 1) q hp hq).symm
    (firstPage_prev_d s Y m p q hp hq) (firstPage_d s Y m p q hp hq)

/-- The full alternating coface complex computes E₁ homology in the indicated
column of every sufficiently long finite tower. -/
def rowHomologyIso (p q : ℕ) (hp : p < l) (hq : q < m) :
    (row s Y q).homology p ≅ ((sequence s Y m l).page 1).homology (p, q) :=
  (row s Y q).homologyIsoSc' (p - 1) p (p + 1)
    (by
      cases p with
      | zero => exact (ComplexShape.up ℕ).prev_eq_self' _ (fun i => Nat.succ_ne_zero i)
      | succ p => exact (ComplexShape.up ℕ).prev_eq' (show p + 1 = p + 1 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show p + 1 = p + 1 from rfl)) ≪≫
  ShortComplex.homologyMapIso (rowScIso s Y m p q hp hq) ≪≫
  (((sequence s Y m l).page 1).homologyIsoSc' (p - 1, q) (p, q) (p + 1, q)
    (by
      cases p with
      | zero =>
        apply ComplexShape.prev_eq_self'
        intro i h
        have : (i.1 : ℤ) + 1 = 0 := h.1
        omega
      | succ p =>
        apply ComplexShape.prev_eq'
        simp)
    (by apply ComplexShape.next_eq'; simp)).symm

end StackMHS.Weights.BisimplicialTower
