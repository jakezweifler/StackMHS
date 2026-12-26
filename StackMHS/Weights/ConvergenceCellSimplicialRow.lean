module

public import StackMHS.Weights.ConvergenceCellSimplicial
public import StackMHS.Weights.SpectralObjectCellSimplicialDifferential

/-!
# The first differential of the simplicial spectral sequence

In each complete three-term segment of a retained row, cohomology is
computed by mathlib's alternating coface complex applied to levelwise
Betti cohomology in mixed Hodge structures. In particular, the isomorphism
on cohomology through degree l−1 is independent of any arbitrary extension
of the finite first page beyond column l.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open FiniteTower

section Indexed

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx) (X : SimplicialObject C)

/-- The connecting formula also holds after reindexing the stages. -/
theorem connecting_indexed {i j k : ℕ} (f : i ≤ j) (g : j ≤ k)
    (p q : ℕ) (hi : i = p) (hj : j = p + 1) (hk : k = p + 1 + 1)
    (x : ((Cell.single (X _⦋p⦌)).coh P).H q) :
    CellTower.connecting (inc X f) (inc X g) P
      (show (p : ℤ) + q + 1 = (p + 1 : ℕ) + (q : ℤ) by omega)
      ((Cell.pull P (indexedProjection X f p hi hj)).H (p + q)
        (((Cell.single (X _⦋p⦌)).HShift P rfl).symm x)) =
      (Cell.pull P (indexedProjection X g (p + 1) hj hk)).H ((p + 1 : ℕ) + (q : ℤ))
        (((Cell.single (X _⦋p + 1⦌)).HShift P rfl).symm
          ((Cell.pull P (Cell.singleZ (boundary X (p + 1) p))).H q x)) := by
  subst i j k
  exact connecting_piece P X p rfl (by omega) x

end Indexed

variable {K : Type} [Field K] [Geo.Mixed] {l : ℕ} (s : K →+* ℂ)
  (Y : SimplicialObject (SchFT K))

/-- Cosimplicial MHS obtained by taking Hᵠ of each scheme. -/
abbrev levels (q : ℕ) : CosimplicialObject MHSCat.{0} :=
  Y.rightOp ⋙ schemeFunctor s q

/-- The full alternating coface complex of Hᵠ, with all simplicial levels present. -/
abbrev row (q : ℕ) : CochainComplex MHSCat.{0} ℕ :=
  (alternatingCofaceMapComplex _).obj (levels s Y q)

/-- The actual differential of the row is the sum of the face pullbacks. -/
theorem row_d (p q : ℕ) : (row s Y q).d p (p + 1) =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • (schemeFunctor s q).map (Y.δ i).op := by
  exact CochainComplex.of_d (fun n => (levels s Y q).obj ⦋n⦌)
    (AlternatingCofaceMapComplex.objD (levels s Y q)) p

theorem row_d_boundary (p q : ℕ) : (row s Y q).d p (p + 1) =
    MHSCat.ofHom (cellPull s q (Cell.singleZ (boundary Y (p + 1) p))) := by
  rw [row_d]
  change _ = (cellFunctor s q).map (Cell.singleZ (boundary Y (p + 1) p)).op
  rw [boundary_succ, Cell.singleZ_sum, op_sum, Functor.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Cell.singleZ_zsmul, op_zsmul, Functor.map_zsmul]
  rfl

theorem levelIso_inv_apply (p q : ℕ) (hp : p < l)
    (x : (Cell.single (Y _⦋p⦌)).HB (Sp.pt s) ℚ q) :
    (MHSCat.hom (levelIso s Y p hp q).inv).toLinearMap x =
      Cell.pullB (Sp.pt s) ℚ (p + q) (columnProjection Y p hp)
        (((Cell.single (Y _⦋p⦌)).shiftB (Sp.pt s) ℚ rfl).symm x) :=
  congrArg (Cell.pullB (Sp.pt s) ℚ (p + q) (columnProjection Y p hp))
    (cellShiftIso_inv_apply s _ rfl x)

/-- The octahedral connecting arrow in adjacent intervals. -/
abbrev connectingMap (l p q : ℕ) :=
  MHSCat.ofHom ((cellDelta s (p + q)
      (CellTower.transition (tower l Y) (columnArrow l (p + 1)))
      (show (p : ℤ) + q + 1 = (p + 1 : ℕ) + (q : ℤ) by omega)).comp
    (cellPull s (p + q) (Cell.inCone (CellTower.transition (tower l Y) (columnArrow l p)))))

theorem levelIso_inv_connecting (p q : ℕ) (hp : p + 1 < l) :
    (levelIso s Y p (Nat.lt_of_succ_lt hp) q).inv ≫ connectingMap s Y l p q =
      (row s Y q).d p (p + 1) ≫ (levelIso s Y (p + 1) hp q).inv := by
  refine Eq.trans ?_ (congrArg (fun f => f ≫ (levelIso s Y (p + 1) hp q).inv)
    (row_d_boundary s Y p q).symm)
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  refine (congrArg (MHSCat.hom (connectingMap s Y l p q)).toLinearMap
    (levelIso_inv_apply s Y p q (Nat.lt_of_succ_lt hp) x)).trans ?_
  refine Eq.trans ?_ (levelIso_inv_apply s Y (p + 1) q hp
    (Cell.pullB (Sp.pt s) ℚ q (Cell.singleZ (boundary Y (p + 1) p)) x)).symm
  exact connecting_indexed (CellTower.cochains s) Y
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

/-- On every pair of retained columns, the horizontal map on E₁ is the alternating
sum of the cohomological face maps. -/
@[reassoc]
theorem firstPage_d (p q : ℕ) (hp : p < l) :
    (firstPageIso s Y p q hp.le).inv ≫ ((sequence s Y l).page 1).d (p, q) (p + 1, q) =
      (row s Y q).d p (p + 1) ≫ (firstPageIso s Y (p + 1) q hp).inv := by
  exact compare_d (CellTower.firstPageIso s (tower (l + 1) Y) (supported s Y _) p q)
    (CellTower.firstPageIso s (tower (l + 1) Y) (supported s Y _) (p + 1) q)
    (levelIso s Y p (Nat.lt_succ_of_le hp.le) q)
    (levelIso s Y (p + 1) (Nat.lt_succ_of_le hp) q)
    (CellTower.firstPage_d s (tower (l + 1) Y) (supported s Y _) p q)
    (levelIso_inv_connecting s Y p q (Nat.lt_succ_of_le hp))

theorem firstPage_prev_d (p q : ℕ) (hp : p < l) :
    (firstPageIso s Y (p - 1) q (show p - 1 ≤ l by omega)).inv ≫
        ((sequence s Y l).page 1).d (p - 1, q) (p, q) =
      (row s Y q).d (p - 1) p ≫ (firstPageIso s Y p q hp.le).inv := by
  cases p with
  | zero =>
    have h₁ : ((sequence s Y l).page 1).d (0, q) (0, q) = 0 := by
      apply HomologicalComplex.shape
      intro h
      have : (0 : ℤ) + 1 = 0 := h.1
      omega
    have h₂ : (row s Y q).d 0 0 = 0 := HomologicalComplex.shape _ _ _ (Nat.succ_ne_zero _)
    erw [h₁, h₂, comp_zero, zero_comp]
    rfl
  | succ p => exact firstPage_d s Y p q (by omega)

/-- The actual three-term complexes, including the incoming zero arrow in
column zero, agree strictly below the truncation bound. -/
def rowScIso (p q : ℕ) (hp : p < l) :
    (row s Y q).sc' (p - 1) p (p + 1) ≅
      ((sequence s Y l).page 1).sc' (p - 1, q) (p, q) (p + 1, q) :=
  ShortComplex.isoMk
    (firstPageIso s Y (p - 1) q (show p - 1 ≤ l by omega)).symm
    (firstPageIso s Y p q hp.le).symm
    (firstPageIso s Y (p + 1) q hp).symm
    (firstPage_prev_d s Y p q hp) (firstPage_d s Y p q hp)

/-- The full alternating coface complex computes E₁ homology in the indicated
column of every sufficiently long finite tower. -/
def rowHomologyIso (p q : ℕ) (hp : p < l) :
    (row s Y q).homology p ≅ ((sequence s Y l).page 1).homology (p, q) :=
  (row s Y q).homologyIsoSc' (p - 1) p (p + 1)
    (by
      cases p with
      | zero => exact (ComplexShape.up ℕ).prev_eq_self' _ (fun i => Nat.succ_ne_zero i)
      | succ p => exact (ComplexShape.up ℕ).prev_eq' (show p + 1 = p + 1 from rfl))
    ((ComplexShape.up ℕ).next_eq' (show p + 1 = p + 1 from rfl)) ≪≫
  ShortComplex.homologyMapIso (rowScIso s Y p q hp) ≪≫
  (((sequence s Y l).page 1).homologyIsoSc' (p - 1, q) (p, q) (p + 1, q)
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

variable {n : ℕ} (sm : ∀ p : ℕ, p ≤ l → Smooth (Y _⦋p⦌).π)
  (pr : ∀ p : ℕ, p ≤ l → IsProjective (Y _⦋p⦌).π)

/-- The bottom coface complex computes the intrinsic weight-zero object of
simplicial cohomology. Only levels through the finite cutoff l must be smooth
projective. One may always take l = n+1. -/
def rowWeightZeroIso (h : n < l) :
    (row s Y 0).homology n ≅ (MHSCat.weight 0).obj (MHSCat.of (simplicialMHS s n Y)) :=
  rowHomologyIso s Y n 0 h ≪≫ weightZeroIso s Y sm pr h

/-- A row of scheme cohomology with the alternating coface differential
computes the intrinsic weight q graded piece of simplicial cohomology. -/
def rowGrWeightIso (h : n < l) (q : ℕ) (hq : q ≤ n) :
    (row s Y q).homology (n - q) ≅
      (MHSCat.grWeight q).obj (MHSCat.of (simplicialMHS s n Y)) :=
  rowHomologyIso s Y (n - q) q (show n - q < l by omega) ≪≫ grWeightIso s Y sm pr h q hq

/-- Rational cohomology of the alternating complex of H⁰ groups is the
actual weight-zero subspace of stable simplicial Betti cohomology. -/
def rowWeightZeroEquiv (h : n < l) :
    ((MHSCat.forget.mapHomologicalComplex _).obj (row s Y 0)).homology n ≃ₗ[ℚ]
      (simplicialMHS s n Y).W 0 :=
  (mapHomologyIso MHSCat.forget (row s Y 0) n ≪≫
    MHSCat.forget.mapIso (rowWeightZeroIso s Y sm pr h)).toLinearEquiv

end StackMHS.Weights.SimplicialTower
