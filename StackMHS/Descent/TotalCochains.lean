module

public import StackMHS.Descent.Totalization
public import StackMHS.Betti.Cell.Devissage

/-!
# Cochains on a totalized cell

A cochain on the totalization is a cochain of cochains. The identification
is natural for the outer cell and the inner diagram, and compatible with
the differential including the Koszul sign. This transfers the finite cell
dévissage criterion to maps of the totalized complexes.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow

universe u v u' v' w

namespace StackMHS.Descent.Totalization

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
variable (F : D ⥤ Cell C) (P : Cᵒᵖ ⥤ Cx.{w}) {A B : Cell D} {m n : ℤ}

/-- Coefficients on D obtained by taking cochains of the inner cells. -/
abbrev iter := F.op ⋙ Cell.cohFunctor P

/-- Read a cochain of cochains as a single cochain. -/
def expand (A : Cell D) (n : ℤ) :
    (A.coh (iter F P)).E n →+ ((obj F A).coh P).E n where
  toFun x := {
    val i r := (x.val i.1 (n - A.deg i.1)).val i.2 r
    supp i r hi := by
      apply (x.val i.1 (n - A.deg i.1)).supp
      change (inner F A i.1).deg i.2 + r ≠ n - A.deg i.1
      simp only [obj_deg, degree] at hi
      omega }
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem val_expand (x : (A.coh (iter F P)).E n) (i : Index F A) (r : ℤ) :
    (expand F P A n x).val i r = (x.val i.1 (n - A.deg i.1)).val i.2 r := rfl

theorem expand_bijective (A : Cell D) (n : ℤ) : Function.Bijective (expand F P A n) := by
  constructor
  · intro x y h
    apply Cell.coh_ext'
    intro i q hq
    obtain rfl : q = n - A.deg i := by omega
    apply Cell.coh_ext
    intro j r
    exact congrArg (fun z => z.val ⟨i,j⟩ r) h
  · intro x
    let y : (A.coh (iter F P)).E n := {
      val i q := if h : q = n - A.deg i then {
        val j r := x.val ⟨i,j⟩ r
        supp j r hj := by
          apply x.supp
          change A.deg i + (inner F A i).deg j + r ≠ n
          change (inner F A i).deg j + r ≠ q at hj
          omega } else 0
      supp i q hi := dite_eq_right (by omega) }
    refine ⟨y, Cell.coh_ext ?_⟩
    rintro ⟨i,j⟩ r
    simp [y]

theorem act_iter {X Y : D} (f : X ⟶ℤ Y) :
    act (iter F P) f = Cell.pull P (evaluate F f) := by
  induction f using FreeAddCommGroup.induction_on <;>
    simp [*, iter, Cell.cohFunctor_map] <;> rfl

theorem act_block (f : ∀ i j, A.X i ⟶ℤ B.X j)
    (hf : ∀ i j, n - A.deg i ≠ m - B.deg j → f i j = 0)
    (x : (B.coh (iter F P)).E m) (i : Index F A) (r : ℤ) :
    (∑ j : Index F B, (act P (block F f i j)).f r ((expand F P B m x).val j r)) =
      (∑ j, (act (iter F P) (f i.1 j)).f (n - A.deg i.1)
        (x.val j (n - A.deg i.1))).val i.2 r := by
  rw [Fintype.sum_sigma]
  erw [Cell.val_sum (A := inner F A i.1) (P := P)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : n - A.deg i.1 = m - B.deg j
  · rw [h, act_iter]
    rfl
  · simp [block, hf _ _ h]
    rfl

theorem act_vertical (x : (A.coh (iter F P)).E m) (i : Index F A) (r : ℤ) :
    (∑ j : Index F A, (act P (vertical F i j)).f r ((expand F P A m x).val j r)) =
      Cx.sign (A.deg i.1) • ∑ d,
        (act P ((inner F A i.1).d i.2 d)).f r ((x.val i.1 (m - A.deg i.1)).val d r) := by
  obtain ⟨a,b⟩ := i
  rw [Fintype.sum_sigma, Fintype.sum_eq_single a (fun j hj =>
    Finset.sum_eq_zero fun l _ => by simp [vertical_off F hj.symm])]
  simp [Finset.smul_sum]

/-- The expansion respects the horizontal and vertical differentials. -/
theorem expand_d (h : m + 1 = n) (x : (A.coh (iter F P)).E m) :
    expand F P A n ((A.coh (iter F P)).d h x) =
      ((obj F A).coh P).d h (expand F P A m x) := by
  apply Cell.coh_ext
  intro i r
  have hb := act_block F P A.d (m := m) (n := n)
    (fun i j hij => A.d_deg i j (by omega)) x i r
  have hq : m - A.deg i.1 + 1 = n - A.deg i.1 := by omega
  rw [val_expand, Cell.val_d' h x i.1 hq, Cell.val_d]
  erw [Cell.val_add (A := inner F A i.1) (P := P), Cell.val_zsmul,
    Cell.val_d (A := inner F A i.1)]
  simp only [obj_d, map_add, Cx.add_f, AddMonoidHom.add_apply, Finset.sum_add_distrib]
  erw [hb, act_vertical]
  rw [obj_deg, degree, Cx.sign_add, mul_smul, smul_add, add_assoc]
  rfl

/-- The cochain complex of a total cell agrees with the iterated total complex. -/
def expandIso (A : Cell D) : A.coh (iter F P) ≅ (obj F A).coh P :=
  Cx.Hom.toIso { f := expand F P A, comm h x := (expand_d F P h x).symm } (expand_bijective F P A)

theorem expandIso_natural (f : A ⟶ B) :
    Cell.pull (iter F P) f ≫ (expandIso F P A).hom =
      (expandIso F P B).hom ≫ Cell.pull P (map F f) := by
  apply Cx.Hom.ext
  intro n x
  apply Cell.coh_ext
  intro i r
  exact (act_block F P f.f (m := n) (n := n)
    (fun i j hij => f.f_deg i j (by omega)) x i r).symm

section Natural

variable {F G : D ⥤ Cell C}

/-- Contravariance of the iterated coefficient system. -/
def trans (t : F ⟶ G) : iter G P ⟶ iter F P :=
  Functor.whiskerRight (NatTrans.op t) (Cell.cohFunctor P)

theorem act_diag (t : F ⟶ G) (x : (A.coh (iter G P)).E n) (i : Index F A) (r : ℤ) :
    (∑ j : Index G A, (act P (diag t i j)).f r ((expand G P A n x).val j r)) =
      ((Cell.pull P (t.app (A.X i.1))).f (n - A.deg i.1)
        (x.val i.1 (n - A.deg i.1))).val i.2 r := by
  obtain ⟨a,b⟩ := i
  rw [Fintype.sum_sigma, Fintype.sum_eq_single a (fun j hj =>
    Finset.sum_eq_zero fun l _ => by simp [diag_off t hj.symm])]
  simp only [diag_self]
  rfl

theorem expandIso_natural_trans (A : Cell D) (t : F ⟶ G) :
    A.cohTrans (trans P t) ≫ (expandIso F P A).hom =
      (expandIso G P A).hom ≫ Cell.pull P (mapTrans A t) := by
  apply Cx.Hom.ext
  intro n x
  exact Cell.coh_ext fun i r => (act_diag P t x i r).symm

/-- A map of totalized complexes induces an isomorphism on Hⁿ whenever
the inner maps give surjections, bijections, injections on the three
adjacent diagonals. -/
theorem bijective_pull_mapTrans (A : Cell D) (t : F ⟶ G) (n : ℤ)
    (hs : ∀ i, Function.Surjective ((Cell.pull P (t.app (A.X i))).H (n - 1 - A.deg i)))
    (hb : ∀ i, Function.Bijective ((Cell.pull P (t.app (A.X i))).H (n - A.deg i)))
    (hi : ∀ i, Function.Injective ((Cell.pull P (t.app (A.X i))).H (n + 1 - A.deg i))) :
    Function.Bijective ((Cell.pull P (mapTrans A t)).H n) := by
  have h : Function.Bijective ((A.cohTrans (trans P t)).H n) :=
    A.bijective_cohNat_H (f := .ofNatTrans (trans P t)) n hs hb hi
  have e := congrArg (fun f => Cx.Hom.H f n) (expandIso_natural_trans P A t)
  rw [Cx.comp_H, Cx.comp_H] at e
  have h' : Function.Bijective
      (((expandIso F P A).hom.H n).comp ((A.cohTrans (trans P t)).H n)) :=
    (Cx.iso_qiso (expandIso F P A) n).comp h
  rw [e] at h'
  exact (Function.Bijective.of_comp_iff _ (Cx.iso_qiso (expandIso G P A) n)).mp h'

end Natural

end StackMHS.Descent.Totalization
