module

public import StackMHS.Duality.GermOpen
public import StackMHS.Hodge.Cx.Cart

/-!
# Mayer–Vietoris for invariant cochains

A degreewise projection suffices to split supports in a union. This
gives both exact sequences, with the ordinary one obtained by splitting
supports in a union of closed complements.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Set
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti (Zone)
open scoped Simplicial

namespace StackMHS.Betti.GermSum.Sections

variable {X R : Type} [TopologicalSpace X] [TopologicalSpace R] {s t : C(R,X)}
    {V W : Set X} {i : ℤ}

def Saturated (s t : C(R,X)) (V : Set X) : Prop := ∀ e, t e ∈ V ↔ s e ∈ V

theorem Saturated.compl (hv : Saturated s t V) : Saturated s t Vᶜ :=
  fun e => not_congr (hv e)

theorem Saturated.inter (hv : Saturated s t V) (hw : Saturated s t W) :
    Saturated s t (V ∩ W) := fun e => and_congr (hv e) (hw e)

theorem Saturated.union (hv : Saturated s t V) (hw : Saturated s t W) :
    Saturated s t (V ∪ W) := fun e => or_congr (hv e) (hw e)

theorem split_germs [TopologicalSpace.MetrizableSpace X]
    (o : (IsOpen V ∧ IsOpen W) ∨ (IsClosed V ∧ IsClosed W))
    (c : (cochains X).E i) (hc : support c ⊆ V ∪ W) :
    ∃ a b : (cochains X).E i, support a ⊆ V ∧ support b ⊆ W ∧ a - b = c := by
  obtain ⟨u,rfl⟩ := Zone.toAll_surj c
  have h : Zone.Van (Wᶜ ∩ Vᶜ) u := by
    intro x hx
    exact (notMem_support _ _).mp fun e => (hc e).elim hx.2 hx.1
  obtain ⟨v,hv,he⟩ := Zone.glue_zero (o.elim
    (fun p => Or.inr ⟨p.2.isClosed_compl,p.1.isClosed_compl⟩)
    (fun p => Or.inl ⟨p.2.isOpen_compl,p.1.isOpen_compl⟩)) h
  let a := (Zone.toAll ℚ X).f i v
  let b := (Zone.toAll ℚ X).f i u
  refine ⟨a, a-b, ?_, ?_, sub_sub_cancel _ _⟩
  · intro x hx
    exact by_contra fun hn => hx (hv x hn)
  · intro x hx
    by_contra hn
    apply hx
    rw [map_sub, sub_eq_zero]
    exact he x hn

/-- Degreewise support splitting for a union. -/
def Splits (s t : C(R,X)) (V W : Set X) : Prop :=
  ∀ (i : ℤ) (z : (fixed s t).cx.E i), z ∈ supported s t (V ∪ W) i →
    ∃ a b : (fixed s t).cx.E i, a ∈ supported s t V i ∧ b ∈ supported s t W i ∧ a - b = z

theorem splits_of_cutoff {S : Scheme.{0}} {b : S.pt ℂ} {Y : SimplicialObject (SFT S)}
    {h : Faces Y} {c : (cochains (level b Y 0)).E 0} (hn : Normalized b h c)
    {V W : Set (level b Y 0)}
    (hv : Saturated (drop b Y 0) (tip b Y) V)
    (hw : Saturated (drop b Y 0) (tip b Y) W)
    (o : (IsOpen V ∧ IsOpen W) ∨ (IsClosed V ∧ IsClosed W)) :
    Splits (drop b Y 0) (tip b Y) V W := by
  intro i z hz
  obtain ⟨u,v,hu,hv',he⟩ := split_germs o _ ((mem_supported _ _ _ _).mp hz)
  let f := fixedRows b Y
  refine ⟨f.sub _ (project_fixed hn u), f.sub _ (project_fixed hn v),
    (mem_supported _ _ _ _).mpr (support_project hn (fun e => (hv e).mp) hu),
    (mem_supported _ _ _ _).mpr (support_project hn (fun e => (hw e).mp) hv'), ?_⟩
  apply val_injective (drop b Y 0) (tip b Y) i
  rw [map_sub]
  change project hn i u - project hn i v = _
  rw [← map_sub, he]
  exact project_id hn ((fixedRows b Y).val_mem z)

open Cx

theorem compact_shortExact (hs : Splits s t V W) :
    ShortExact
      (prod.lift (extend s t (show V ∩ W ⊆ V from inter_subset_left)) (extend s t inter_subset_right))
      (MV.diff (extend s t (show V ⊆ V ∪ W from subset_union_left)) (extend s t subset_union_right)) where
  inj i _ _ e := forget_injective s t (V ∩ W) i
    (congrArg ((forget s t V).f i) (congrArg prod.fst e))
  exact i z := by
    rw [MV.diff_f, sub_eq_zero]
    constructor
    · intro e
      let a := (supported s t V).val (prod.fst z)
      have h : a = (supported s t W).val (prod.snd z) :=
        congrArg ((supported s t (V ∪ W)).val (i := i)) e
      have ha : a ∈ supported s t (V ∩ W) i := by
        apply (mem_supported _ _ _ _).mpr
        apply subset_inter
        · exact support_forget s t (prod.fst z)
        · rw [h]
          exact support_forget s t (prod.snd z)
      exact ⟨(supported s t _).sub a ha, prod.ext rfl ((supported s t W).val_ext h)⟩
    · rintro ⟨a,rfl⟩
      rfl
  surj i z := by
    obtain ⟨a,b,ha,hb,e⟩ := hs i _ ((supported s t _).val_mem z)
    refine ⟨prod.mk ((supported s t V).sub a ha) ((supported s t W).sub b hb), ?_⟩
    rw [MV.diff_f]
    exact (supported s t _).val_ext e

theorem ordinary_shortExact (hs : Splits s t Vᶜ Wᶜ) :
    ShortExact
      (prod.lift (restrict s t (show V ⊆ V ∪ W from subset_union_left))
        (restrict s t subset_union_right))
      (MV.diff (restrict s t (show V ∩ W ⊆ V from inter_subset_left))
        (restrict s t inter_subset_right)) where
  inj i a b e := by
    obtain ⟨a,rfl⟩ := read_surjective s t _ _ a
    obtain ⟨b,rfl⟩ := read_surjective s t _ _ b
    have hv : (read s t V).f i a = (read s t V).f i b := congrArg prod.fst e
    have hw : (read s t W).f i a = (read s t W).f i b := congrArg prod.snd e
    rw [← sub_eq_zero, ← map_sub, read_zero] at hv hw ⊢
    exact fun x hx => hx.elim (hv x) (hw x)
  exact i z := by
    rw [MV.diff_f, sub_eq_zero]
    constructor
    · obtain ⟨a,ha⟩ := read_surjective s t V i (prod.fst z)
      obtain ⟨b,hb⟩ := read_surjective s t W i (prod.snd z)
      rw [← ha, ← hb, restrict_read, restrict_read]
      intro e
      have he : a-b ∈ supported s t (Vᶜ ∪ Wᶜ) i := by
        rw [← compl_inter]
        exact ((supported s t (V ∩ W)ᶜ).π_eq _ _).mp e
      obtain ⟨u,v,hu,hv,eq⟩ := hs i _ he
      refine ⟨(read s t (V ∪ W)).f i (a-u), prod.ext ?_ ?_⟩
      · change (read s t V).f i (a-u) = _
        rw [map_sub, show (read s t V).f i u = 0 from
          ((supported s t Vᶜ).π_eq_zero _).mpr hu, sub_zero, ha]
      · change (read s t W).f i (a-u) = _
        have h : a-u = b-v := by rw [sub_eq_iff_eq_add.mp eq.symm]; abel
        rw [h]
        rw [map_sub, show (read s t W).f i v = 0 from
          ((supported s t Wᶜ).π_eq_zero _).mpr hv, sub_zero, hb]
    · rintro ⟨x,rfl⟩
      obtain ⟨x,rfl⟩ := read_surjective s t _ _ x
      rfl
  surj i z := by
    obtain ⟨a,rfl⟩ := read_surjective s t _ _ z
    refine ⟨prod.mk ((read s t V).f i a) 0, ?_⟩
    rw [MV.diff_f, prod.fst_mk, prod.snd_mk, map_zero, sub_zero]
    rfl

end StackMHS.Betti.GermSum.Sections
