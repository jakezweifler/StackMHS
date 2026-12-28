module

public import StackMHS.Weights.RelativeBisimplicialStage

/-!
# Signs of the augmented first differential

The arrow out of the ambient column is ordinary pullback to the vertices.
In subsequent degrees the cone sign multiplies the alternating pullback
by −1. The sign will be absorbed by alternating the column comparison.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cell
open StackMHS.Descent
open SimplicialObject.Augmented (point)
open scoped Simplicial

namespace StackMHS.Weights.RelativeBisimplicial

open BisimplicialTower (column_exact project)

variable {C : Type*} [Category* C]
  (A : SimplicialObject (SimplicialObject.Augmented C))
  {X : SimplicialObject C} (u : A ⋙ point ⟶ X) (m : ℕ) (P : Cᵒᵖ ⥤ Cx)
  {i j q : ℤ}

abbrev rowCell (p : ℕ) := SimplicialCell.obj m ((rows A) _⦋p⦌)

/-- Remove the shift of the cone and then the shift of the outer simplex. -/
def unshift (p : ℕ) (h : (p : ℤ) + q + 1 = i) :
    ((positive A m p).coh P).H i ≃+ ((rowCell A m p).coh P).H q :=
  (((rowCell A m p).shift p).HShift P
    (show 1 + ((p : ℤ) + q) = i by omega)).trans ((rowCell A m p).HShift P rfl)

theorem unshift_apply (p : ℕ) (h : (p : ℤ) + q + 1 = i) {r : ℤ} (hr : (p : ℤ) + q = r)
    (x : ((positive A m p).coh P).H i) :
    unshift A m P p h x = (rowCell A m p).HShift P hr
      (((rowCell A m p).shift p).HShift P (show 1 + r = i by omega) x) := by
  subst r
  rfl

/-- With no lower rows the leading projection is an isomorphism on cohomology. -/
theorem project_zero_qiso :
    (pull P (project (SimplicialCell.functor C m) (rows A) 0)).Qiso := by
  apply (column_exact (SimplicialCell.functor C m) P (rows A) 0).qiso_f_iff.mpr
  intro n
  have := (source A m 0).subsingleton_coh_E (P := P) (n := n) fun i => isEmptyElim i
  exact inferInstanceAs (Subsingleton (((source A m 0).coh P).H n))

/-- d₁ in arity zero is pullback along the actual map of simplicial schemes. -/
theorem delta_first (e : q + 1 = j) (x : ((SimplicialCell.obj m X).coh P).H q) :
    unshift A m P 0 (show ((0 : ℕ) : ℤ) + q + 1 = j by omega)
      ((layer_exact A u m P 1).δ e ((pull P (proj A u m 0)).H q x)) =
      (pull P (SimplicialCell.map m (vertex A ≫ u))).H q x := by
  have h := initial_delta P (column_exact (SimplicialCell.functor C m) P (rows A) 0)
    _ _ (sourceInclusion_augment A u m (Nat.le_succ 0)) e x
  have ha : partialAugment A u m 1 = project (SimplicialCell.functor C m) (rows A) 0 ≫
      (rowCell A m 0).shiftZeroIso.hom ≫ SimplicialCell.map m (vertex A ≫ u) :=
    augment_zero A u m
  conv_rhs at h => erw [ha, pull_comp, Cx.comp_H, AddMonoidHom.comp_apply]
  have h' := (project_zero_qiso A m P q).1 h
  erw [unshift_apply A m P 0 _ (zero_add q)]
  erw [h', pull_comp, Cx.comp_H, AddMonoidHom.comp_apply, HShift_zero]

/-- The formal alternating boundary on the resolution direction. -/
abbrev rowBoundary (p : ℕ) : rowCell A m (p + 1) ⟶ rowCell A m p :=
  Totalization.evaluate (SimplicialCell.functor C m)
    (SimplicialCell.boundary (rows A) (p + 1) p)

/-- In arity p+1 the d₁ under the uncorrected shift is the negative
of the alternating pullback, since it is in the source of a cone. -/
theorem delta_positive (p : ℕ) (h : (p : ℤ) + q + 1 = i) (e : i + 1 = j)
    (x : ((positive A m p).coh P).H i) :
    unshift A m P (p + 1) (show ((p + 1 : ℕ) : ℤ) + q + 1 = j by omega)
      ((layer_exact A u m P (p + 2)).δ e ((pull P (proj A u m (p + 1))).H i x)) =
      -(pull P (rowBoundary A m p)).H q (unshift A m P p h x) := by
  let a := project (SimplicialCell.functor C m) (rows A) p
  have hd := coneMap_delta P (column_exact (SimplicialCell.functor C m) P (rows A) (p + 1))
    _ _ (sourceInclusion_augment A u m (Nat.le_succ (p + 1))) e
    (show 1 + ((p : ℤ) + q) = i by omega)
    (show 1 + (((p + 1 : ℕ) : ℤ) + q) = j by omega)
    ((pull P (shiftMap a 1)).H i x)
  erw [HShift_naturality] at hd
  erw [unshift_apply A m P (p + 1) _ rfl, unshift_apply A m P p _ rfl]
  change (rowCell A m (p + 1)).HShift P rfl
    ((((rowCell A m (p + 1)).shift ((p + 1 : ℕ) : ℤ)).HShift P _)
      ((layer_exact A u m P (p + 2)).δ e
        ((pull P (πCone (partialAugment A u m (p + 1)) ≫ shiftMap a 1)).H i x))) = _
  erw [pull_comp P (πCone (partialAugment A u m (p + 1))) (shiftMap a 1),
    Cx.comp_H, AddMonoidHom.comp_apply, hd,
    map_neg ((rowCell A m (p + 1)).HShift P
      (show ((p + 1 : ℕ) : ℤ) + q = ((p + 1 : ℕ) : ℤ) + q from rfl))]
  exact congrArg Neg.neg (BisimplicialTower.column_delta (SimplicialCell.functor C m)
    P (rows A) p rfl (show (p : ℤ) + q + 1 = ((p + 1 : ℕ) : ℤ) + q by omega)
    (((rowCell A m p).shift p).HShift P (show 1 + ((p : ℤ) + q) = i by omega) x))

/-- Simplicial object in arity p, with the ambient in arity zero. -/
def level (X : SimplicialObject C) : ℕ → SimplicialObject C
  | 0 => X
  | p + 1 => (rows A) _⦋p⦌

abbrev entry (X : SimplicialObject C) (p : ℕ) := SimplicialCell.obj m (level A X p)

/-- Unsigned augmentation and alternating face maps on the finite row cells. -/
def boundary : ∀ p : ℕ, entry A m X (p + 1) ⟶ entry A m X p
  | 0 => SimplicialCell.map m (vertex A ≫ u)
  | p + 1 => rowBoundary A m p

/-- Correct the cone sign by multiplying the comparison in arity p+1 by (−1)^p. -/
def back (X : SimplicialObject C) (p : ℕ) (h : (p : ℤ) + q = i)
    (x : ((entry A m X p).coh P).H q) : ((layer A m X p).coh P).H i := by
  cases p with
  | zero =>
    obtain rfl : i = q := by omega
    exact x
  | succ p =>
    exact (unshift A m P p (show (p : ℤ) + q + 1 = i by omega)).symm (Cx.sign p • x)

theorem delta (p : ℕ) (h : (p : ℤ) + q = i) (e : i + 1 = j)
    (x : ((entry A m X p).coh P).H q) :
    (layer_exact A u m P (p + 1)).δ e
      ((pull P (proj A u m p)).H i (back A m P X p h x)) =
      back A m P X (p + 1) (show ((p + 1 : ℕ) : ℤ) + q = j by omega)
        ((pull P (boundary A u m p)).H q x) := by
  cases p with
  | zero =>
    obtain rfl : i = q := by omega
    apply (unshift A m P 0 (show ((0 : ℕ) : ℤ) + i + 1 = j by omega)).injective
    change _ = unshift A m P 0 _ ((unshift A m P 0 _).symm
      (Cx.sign 0 • (pull P (SimplicialCell.map m (vertex A ≫ u))).H i x))
    rw [AddEquiv.apply_symm_apply, Cx.sign_zero, one_smul]
    exact delta_first A u m P e x
  | succ p =>
    apply (unshift A m P (p + 1) (show ((p + 1 : ℕ) : ℤ) + q + 1 = j by omega)).injective
    let a := unshift A m P p (show (p : ℤ) + q + 1 = i by omega)
    let b := unshift A m P (p + 1) (show ((p + 1 : ℕ) : ℤ) + q + 1 = j by omega)
    change b ((layer_exact A u m P (p + 2)).δ e
        ((pull P (proj A u m (p + 1))).H i (a.symm (Cx.sign p • x)))) =
      b (b.symm (Cx.sign (p + 1 : ℕ) • (pull P (rowBoundary A m p)).H q x))
    erw [delta_positive A u m P p (show (p : ℤ) + q + 1 = i by omega) e,
      AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_zsmul,
      Nat.cast_add, Nat.cast_one, Cx.sign_add_one, neg_smul]

theorem connecting (p : ℕ) (h : (p : ℤ) + q = i) (e : i + 1 = j)
    (x : ((entry A m X p).coh P).H q) :
    CellTower.connecting (inc A u m (Nat.le_succ p)) (inc A u m (Nat.le_succ (p + 1))) P e
      ((pull P (piece A u m p)).H i (back A m P X p h x)) =
      (pull P (piece A u m (p + 1))).H j
        (back A m P X (p + 1) (show ((p + 1 : ℕ) : ℤ) + q = j by omega)
          ((pull P (boundary A u m p)).H q x)) := by
  rw [connecting_piece, delta A u m P p h e]

end StackMHS.Weights.RelativeBisimplicial
