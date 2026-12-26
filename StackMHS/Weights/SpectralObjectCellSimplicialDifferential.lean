module

public import StackMHS.Weights.SpectralObjectCellSimplicialPiece

/-!
# Connecting maps for adjacent simplicial levels

Compute d₁ by extending a cochain by zero to one more simplicial level.
The vertical differential at that new level is zero. The horizontal part
is precisely pullback by the alternating face boundary. The sign agrees
with `Cell.coneδ` because `Cx.ShortExact.toFiber_δ` intertwines the two
connecting maps.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

variable {C : Type*} [Category* C] (P : Cᵒᵖ ⥤ Cx) (X : SimplicialObject C)
  {n m q : ℤ}

section General

open Cell

/-- Compatibility of the connecting maps for the true short exact sequence
and the cone sequence. -/
theorem coneDesc_δ {A B D : Cell C} (f : A ⟶ B) (g : B ⟶ D) (h : f ≫ g = 0)
    (hs : Cx.ShortExact (pull P g) (pull P f)) (e : n + 1 = m) (x : (A.coh P).H n) :
    (pull P (coneDesc f g h)).H m (hs.δ e x) = coneδ P f e x := by
  apply (Cx.iso_qiso (cohConeIso P f) m).1
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, coneDesc_fiber P f g h hs,
    hs.toFiber_δ, cohConeIso_coneδ]

end General

/-- The extension of a cochain supported on level p to the next stage. -/
abbrev lift (p : ℕ) (x : ((layer X p).coh P).E n) :=
  extend P X (Nat.le_succ p) ((Cell.pull P (projection X p)).f n x)

theorem lift_zero (p : ℕ) (x : ((layer X p).coh P).E n) (k : ℤ) :
    (lift P X p x).val (Fin.last (p + 1)) k = 0 := by
  simp [lift, extend]

theorem lift_penultimate (p : ℕ) (x : ((layer X p).coh P).E n) (k : ℤ) :
    (lift P X p x).val (index (Nat.le_succ p) (Fin.last p)) k = x.val () k := by
  rw [← val_pull_incl P X (Nat.le_succ p), lift, pull_extend, projection_last]

theorem d_lift_last (p : ℕ) (e : n + 1 = m) (x : ((layer X p).coh P).E n) (k : ℤ) :
    (((obj (p + 1) X).coh P).d e (lift P X p x)).val (Fin.last (p + 1)) k =
      (ZArrow.act P (boundary X (p + 1) p)).f k (x.val () k) := by
  rw [Cell.val_d, lift_zero, map_zero, smul_zero, add_zero]
  erw [Fintype.sum_eq_single (index (Nat.le_succ p) (Fin.last p))]
  · rw [lift_penultimate]
    rfl
  · intro j hj
    have h : p + 1 ≠ j.val + 1 := fun he => hj (Fin.ext (by
      change j.val = p
      omega))
    change (ZArrow.act P (boundary X (p + 1) j.val)).f k _ = 0
    rw [boundary_zero _ _ _ h, map_zero]
    rfl

/-- Cohomology classes of consecutive layers are linked by pullback along
the unshifted alternating face boundary. -/
theorem shortExact_δ (p : ℕ) (h : (p : ℤ) + q = n) (e : n + 1 = m)
    (x : ((layer X p).coh P).H n) :
    (Cell.single (X _⦋p + 1⦌)).HShift P (show ((p + 1 : ℕ) : ℤ) + q = m by omega)
      ((shortExact P X (p + 1)).δ e ((Cell.pull P (projection X p)).H n x)) =
      (Cell.pull P (Cell.singleZ (boundary X (p + 1) p))).H q
        ((Cell.single (X _⦋p⦌)).HShift P h x) := by
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj x
  let g := Cell.pull P (inc X (Nat.le_succ (p + 1)))
  have hg : g.f n (lift P X p x) = (Cell.pull P (projection X p)).f n x :=
    pull_extend P X (Nat.le_succ p) _
  have hc := hx.map (Cell.pull P (projection X p))
  obtain ⟨y, hy⟩ := ((shortExact P X (p + 1)).exact m
    (((obj (p + 1) X).coh P).d e (lift P X p x))).mp (by
      change g.f m (((obj (p + 1) X).coh P).d e (lift P X p x)) = 0
      erw [← g.comm, hg, hc.d_zero]
      rfl)
  have hδ := (shortExact P X (p + 1)).δ_cl e hy
  have hc' := (shortExact P X (p + 1)).cycle_of_lift e hy
  rw [Cx.Hom.H_cl _ hx, ← hg]
  erw [hδ, Cell.HShift_cl P _ hc', Cell.HShift_cl P h hx,
    Cx.Hom.H_cl _ ((Cell.eShift_cycle P h x).mpr hx)]
  congr 1
  apply Cell.coh_ext
  intro i k
  cases i
  change y.val () k = _
  rw [← projection_last, hy, d_lift_last]
  simp [Cell.val_pull]

/-- Identify the map between interval cohomology groups without choosing
any representatives of cohomology classes. -/
theorem connecting_piece (p : ℕ) (h : (p : ℤ) + q = n) (e : n + 1 = m)
    (x : ((Cell.single (X _⦋p⦌)).coh P).H q) :
    CellTower.connecting (inc X (Nat.le_succ p)) (inc X (Nat.le_succ (p + 1))) P e
      ((Cell.pull P (pieceProjection X p)).H n (((Cell.single (X _⦋p⦌)).HShift P h).symm x)) =
      (Cell.pull P (pieceProjection X (p + 1))).H m
        (((Cell.single (X _⦋p + 1⦌)).HShift P
          (show ((p + 1 : ℕ) : ℤ) + q = m by omega)).symm
          ((Cell.pull P (Cell.singleZ (boundary X (p + 1) p))).H q x)) := by
  let y := ((Cell.single (X _⦋p⦌)).HShift P h).symm x
  have hy := shortExact_δ P X p h e y
  have hy' : (Cell.single (X _⦋p⦌)).HShift P h y = x := AddEquiv.apply_symm_apply _ _
  rw [hy'] at hy
  rw [← (AddEquiv.eq_symm_apply _).mpr hy]
  unfold CellTower.connecting
  rw [AddMonoidHom.comp_apply]
  erw [← AddMonoidHom.comp_apply ((Cell.pull P (Cell.inCone (inc X (Nat.le_succ p)))).H n),
    ← Cx.comp_H, ← Cell.pull_comp, Cell.inCone_desc]
  exact (coneDesc_δ P _ _ (inc_projection X (p + 1)) (shortExact P X (p + 1)) e _).symm

end StackMHS.Weights.SimplicialTower
