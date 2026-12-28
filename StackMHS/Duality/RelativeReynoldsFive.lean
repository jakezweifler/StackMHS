module

public import StackMHS.Hodge.ExactAt

/-!
# Lifting the image of a projector through an exact sequence

Two short diagram chases in the underlying rational vector spaces give
injectivity and the lifting property for the middle restriction. The
hypotheses only concern the adjacent exact triples and the indicated
commuting squares.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace StackMHS.MHSCat

local notation "L(" f ")" => MHS.Hom.toLinearMap (hom f)

private theorem square_apply {A B A' B' : MHSCat.{0}}
    {p : A ⟶ B} {p' : A' ⟶ B'} {a : A ⟶ A'} {b : B ⟶ B'}
    (h : p ≫ b = a ≫ p') (x : A) :
    L(b) (L(p) x) = L(p') (L(a) x) :=
  congrArg (fun z => L(z) x) h

private theorem fixed_apply {A B : MHSCat.{0}} {a : A ⟶ B} {P : B ⟶ B}
    (h : a ≫ P = a) (x : A) : L(P) (L(a) x) = L(a) x :=
  congrArg (fun z => L(z) x) h

variable {A B C D E A' B' C' D' E' : MHSCat.{0}}
    (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ D) (t : D ⟶ E)
    (p' : A' ⟶ B') (q' : B' ⟶ C') (r' : C' ⟶ D') (t' : D' ⟶ E')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') (d : D ⟶ D') (e : E ⟶ E')
    (Pa : A' ⟶ A') (Pb : B' ⟶ B') (Pc : C' ⟶ C') (Pd : D' ⟶ D')

theorem injective_of_projector
    (hp : Function.Exact L(p) L(q)) (hq : Function.Exact L(q) L(r))
    (hp' : Function.Exact L(p') L(q'))
    (wp : p ≫ b = a ≫ p') (wq : q ≫ c = b ≫ q') (wr : r ≫ d = c ≫ r')
    (wP : p' ≫ Pb = Pa ≫ p') (wb : b ≫ Pb = b)
    (ha : ∀ y, ∃ x, L(a) x = L(Pa) y)
    (hb : Function.Injective L(b)) (hd : Function.Injective L(d)) :
    Function.Injective L(c) := by
  apply (injective_iff_map_eq_zero L(c)).mpr
  intro x hx
  have h : L(r) x = 0 := by
    apply hd
    rw [square_apply wr, hx, map_zero, map_zero]
  obtain ⟨u, rfl⟩ := (hq x).mp h
  obtain ⟨v, hv⟩ := (hp' (L(b) u)).mp ((square_apply wq u).symm.trans hx)
  obtain ⟨z, hz⟩ := ha v
  have hu : L(p) z = u := by
    apply hb
    rw [square_apply wp, hz, ← square_apply wP, hv, fixed_apply wb]
  exact (hp u).mpr ⟨z, hu⟩

theorem lift_of_projector
    (hr : Function.Exact L(r) L(t))
    (hq' : Function.Exact L(q') L(r')) (hr' : Function.Exact L(r') L(t'))
    (wq : q ≫ c = b ≫ q') (wr : r ≫ d = c ≫ r') (wt : t ≫ e = d ≫ t')
    (wPq : q' ≫ Pc = Pb ≫ q') (wPr : r' ≫ Pd = Pc ≫ r')
    (wc : c ≫ Pc = c) (wPc : Pc ≫ Pc = Pc)
    (hb : ∀ y, ∃ x, L(b) x = L(Pb) y) (hd : ∀ y, ∃ x, L(d) x = L(Pd) y)
    (he : Function.Injective L(e)) (z : C') :
    ∃ x, L(c) x = L(Pc) z := by
  obtain ⟨y, hy⟩ := hd (L(r') z)
  rw [square_apply wPr] at hy
  have ht : L(t) y = 0 := by
    apply he
    rw [square_apply wt, hy, map_zero]
    exact hr'.apply_apply_eq_zero _
  obtain ⟨x, rfl⟩ := (hr y).mp ht
  rw [square_apply wr] at hy
  obtain ⟨u, hu⟩ := (hq' (L(Pc) z - L(c) x)).mp (by rw [map_sub, hy, sub_self])
  obtain ⟨v, hv⟩ := hb u
  refine ⟨L(q) v + x, ?_⟩
  rw [map_add, square_apply wq, hv, ← square_apply wPq, hu, map_sub, fixed_apply wc,
    fixed_apply wPc, sub_add_cancel]

end StackMHS.MHSCat
