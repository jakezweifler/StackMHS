module

public import StackMHS.Weights.RelativeBisimplicialTower
public import StackMHS.Weights.BisimplicialRow

/-!
# The relative first differential in mixed Hodge structures

After the sign correction of the column comparison the first differential
out of column zero is the augmentation pullback. Every other horizontal
arrow is the alternating sum of the ordinary simplicial pullbacks.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence
open StackMHS.Betti StackMHS.Descent
open SimplicialObject.Augmented (point)
open scoped Simplicial

namespace StackMHS.Weights.RelativeBisimplicial

open FiniteTower
open SimplicialTower (count_antitone count_cut count_next)

variable {K : Type} [Field K] (s : K →+* ℂ)
  (A : SimplicialObject (SimplicialObject.Augmented (SchFT K)))
  {X : SimplicialObject (SchFT K)} (u : A ⋙ point ⟶ X) (m : ℕ) {l : ℕ}

/-- Pullback of the alternating face boundary on the finite cells. -/
abbrev truncatedD (p q : ℕ) :
    (truncatedFunctor s q m).obj (op (level A X p)) ⟶
      (truncatedFunctor s q m).obj (op (level A X (p + 1))) :=
  (cellFunctor s q).map (boundary A u m p).op

/-- The actual stable pullback in arity zero and alternating differential thereafter. -/
def rowD (q : ℕ) : ∀ p : ℕ,
    (simplicialFunctor s q).obj (op (level A X p)) ⟶
      (simplicialFunctor s q).obj (op (level A X (p + 1)))
  | 0 => (simplicialFunctor s q).map (vertex A ≫ u).op
  | p + 1 => (BisimplicialTower.row s (rows A) q).d p (p + 1)

theorem rowD_first (q : ℕ) : rowD s A u q 0 =
    (simplicialFunctor s q).map (vertex A ≫ u).op := rfl

theorem rowD_succ (q p : ℕ) : rowD s A u q (p + 1) =
    ∑ i : Fin (p + 2), (-1 : ℤ) ^ i.val • (simplicialFunctor s q).map (SimplicialObject.δ (rows A) i).op :=
  BisimplicialTower.row_d s (rows A) p q

theorem truncatedD_stable (p q : ℕ) (hq : q < m) :
    (truncationIso s q (n := m) (by omega)).inv.app (op (level A X p)) ≫
      truncatedD s A u m p q =
      rowD s A u q p ≫
        (truncationIso s q (n := m) (by omega)).inv.app (op (level A X (p + 1))) := by
  cases p with
  | zero => exact ((truncationIso s q (n := m) (by omega)).inv.naturality (vertex A ≫ u).op).symm
  | succ p => exact BisimplicialTower.truncatedD_stable s (rows A) m p q hq

theorem levelIso_inv_apply (p q : ℕ) (hp : p < l)
    (x : (entry A m X p).HB (Sp.pt s) ℚ q) :
    (MHSCat.hom (levelIso s A u m p hp q).inv).toLinearMap x =
      Cell.pullB (Sp.pt s) ℚ (p + q) (projection A u m p hp)
        (back A m (CellTower.cochains s) X p rfl x) :=
  congrArg (Cell.pullB (Sp.pt s) ℚ (p + q) (projection A u m p hp))
    (shiftIso_inv_apply s A m X p rfl x)

abbrev connectingMap (l p q : ℕ) :=
  MHSCat.ofHom ((cellDelta s (p + q)
      (CellTower.transition (tower A u m l) (columnArrow l (p + 1)))
      (show (p : ℤ) + q + 1 = (p + 1 : ℕ) + (q : ℤ) by omega)).comp
    (cellPull s (p + q) (Cell.inCone (CellTower.transition (tower A u m l) (columnArrow l p)))))

theorem levelIso_inv_connecting (p q : ℕ) (hp : p + 1 < l) :
    (levelIso s A u m p (Nat.lt_of_succ_lt hp) q).inv ≫ connectingMap s A u m l p q =
      truncatedD s A u m p q ≫ (levelIso s A u m (p + 1) hp q).inv := by
  apply MHSCat.hom_ext
  apply LinearMap.ext
  intro x
  refine (congrArg (MHSCat.hom (connectingMap s A u m l p q)).toLinearMap
    (levelIso_inv_apply s A u m p q (Nat.lt_of_succ_lt hp) x)).trans ?_
  refine Eq.trans ?_ (levelIso_inv_apply s A u m (p + 1) q hp
    ((MHSCat.hom (truncatedD s A u m p q)).toLinearMap x)).symm
  exact connecting_indexed A u m (CellTower.cochains s)
    (count_antitone (leOfHom (columnArrow l p)))
    (count_antitone (leOfHom (columnArrow l (p + 1)))) p q
    (count_cut p (by omega)) (count_next p (by omega)) (count_next (p + 1) hp) x

private theorem compare_row {D : Type*} [Category* D] {U V W T U' V' W' T' : D}
    (e : U ≅ V) (e' : U' ≅ V') (i : V ≅ W) (i' : V' ≅ W') (j : W ≅ T) (j' : W' ≅ T')
    {a : U ⟶ U'} {b : V ⟶ V'} {c : W ⟶ W'} {d : T ⟶ T'}
    (ha : a = e.hom ≫ b ≫ e'.inv)
    (hb : i.inv ≫ b = c ≫ i'.inv) (hc : j.inv ≫ c = d ≫ j'.inv) :
    ((e ≪≫ i) ≪≫ j).inv ≫ a = d ≫ ((e' ≪≫ i') ≪≫ j').inv := by
  have ht : (e ≪≫ i).inv ≫ a = c ≫ (e' ≪≫ i').inv := by
    rw [ha, Iso.trans_inv, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc,
      ← Category.assoc, hb, Category.assoc]
  rw [Iso.trans_inv, Category.assoc, ht, ← Category.assoc, hc, Category.assoc]
  rfl

/-- E₁ carries the full augmented row differential in the stable range. -/
@[reassoc]
theorem firstPage_d (p q : ℕ) (hp : p < l + 1) (hq : q < m) :
    (firstPageIso s A u m p q hp.le hq).inv ≫
      ((sequence s A u m l).page 1).d (p, q) (p + 1, q) =
    rowD s A u q p ≫ (firstPageIso s A u m (p + 1) q hp hq).inv :=
  compare_row (CellTower.firstPageIso s (tower A u m (l + 2)) (supported s A u m _) p q)
    (CellTower.firstPageIso s (tower A u m (l + 2)) (supported s A u m _) (p + 1) q)
    (levelIso s A u m p (Nat.lt_succ_of_le hp.le) q)
    (levelIso s A u m (p + 1) (Nat.lt_succ_of_le hp) q)
    ((truncationIso s q (n := m) (by omega)).app (op (level A X p)))
    ((truncationIso s q (n := m) (by omega)).app (op (level A X (p + 1))))
    (CellTower.firstPage_d s (tower A u m (l + 2)) (supported s A u m _) p q)
    (levelIso_inv_connecting s A u m p q (Nat.lt_succ_of_le hp))
    (truncatedD_stable s A u m p q hq)

end StackMHS.Weights.RelativeBisimplicial
