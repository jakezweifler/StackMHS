module

public import StackMHS.Descent.Totalization

/-!
# Rows of totalized maps

A row with one supported entry in the outer matrix and one supported
entry in the corresponding inner map yields a single supported entry
of the totalized matrix. These lemmas include signed maps and zero rows.
-/

@[expose] public noncomputable section

open CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)

universe u v u' v'
namespace StackMHS.Descent.Totalization

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (F : D ⥤ Cell C) {A B : Cell D} {f : A ⟶ B}
    {i : A.ι} {j : B.ι} {k : (inner F A i).ι} {l : (inner F B j).ι}
    {a : A.X i ⟶ℤ B.X j} {b : (inner F A i).X k ⟶ℤ (inner F B j).X l}

theorem map_row (h : f.Row i j a) (h' : (evaluate F a).Row k l b) :
    (map F f).Row ⟨i,k⟩ ⟨j,l⟩ b := by
  constructor
  · simp only [map_f, block, h.eq]
    exact h'.eq
  · rintro ⟨p,q⟩ hne
    simp only [map_f, block]
    by_cases e : p = j
    · subst p
      rw [h.eq]
      exact h'.off q (fun e => hne (congrArg (Sigma.mk _) e))
    · rw [h.off _ e, map_zero, Cell.zero_f]

theorem map_row_of {g : A.X i ⟶ B.X j} (h : f.Row i j (of g)) (h' : (F.map g).Row k l b) :
    (map F f).Row ⟨i,k⟩ ⟨j,l⟩ b :=
  map_row F h (by rw [evaluate_of]; exact h')

theorem map_row_signed {g : A.X i ⟶ B.X j} {s : ℤ} (h : f.Row i j (s • of g))
    (h' : (F.map g).Row k l b) : (map F f).Row ⟨i,k⟩ ⟨j,l⟩ (s • b) := by
  apply map_row F h
  rw [map_zsmul, evaluate_of]
  exact ⟨by rw [Cell.zsmul_f, h'.eq], fun _ he => by rw [Cell.zsmul_f, h'.off _ he, smul_zero]⟩

theorem map_row_zero (h : f.Row i j 0) (k : (inner F A i).ι) (p : Index F B) :
    (map F f).f ⟨i,k⟩ p = 0 := by
  simp only [map_f, block, h.entry, zero_comp, map_zero, Cell.zero_f]

theorem mapTrans_row {F G : D ⥤ Cell C} (t : F ⟶ G) {i : A.ι}
    {k : (inner F A i).ι} {l : (inner G A i).ι}
    {b : (inner F A i).X k ⟶ℤ (inner G A i).X l} (h : (t.app (A.X i)).Row k l b) :
    (mapTrans A t).Row ⟨i,k⟩ ⟨i,l⟩ b := by
  constructor
  · rw [mapTrans_f, diag_self]
    exact h.eq
  · rintro ⟨p,q⟩ he
    by_cases e : p = i
    · subst p
      rw [mapTrans_f, diag_self]
      exact h.off _ (fun e => he (congrArg (Sigma.mk _) e))
    · exact diag_off t (Ne.symm e) _ _

end StackMHS.Descent.Totalization
