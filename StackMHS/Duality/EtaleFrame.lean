module

public import StackMHS.Duality.EtaleFrameGeometry
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Perm

/-!
# A splitting frame with constant degrees

For a proper étale map whose fibres have cardinality n+1, its full
frame scheme consists of tuples of n+1 distinct sheets. Analytically
these are bijections from Fin (n+1) to a fibre. Fixing the image of a
single index leaves n! possible orders of the remaining sheets.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace StackMHS.Betti.FiniteTransfer

variable {S : Scheme.{0}} (s : S.pt ℂ) {E X : SFT S} (p : E ⟶ X)
  [IsProper p.hom] [Etale p.hom] {n : ℕ}
  (h : ∀ x : X.pt s, Nat.card (fiber s p x) = n + 1)

/-- Label each original fibre, and read a full tuple as a permutation of those labels. -/
def tuplePerm (x : X.pt s) :
    fiber s (tupleBase p (n+1)) x ≃ Equiv.Perm (Fin (n+1)) :=
  (tupleEquiv s p (n+1) x).trans
    ((Equiv.embeddingCongr (Equiv.refl _) (Finite.equivFinOfCardEq (h x))).trans
      (Equiv.embeddingEquivOfFinite _))

theorem tuplePerm_apply (x : X.pt s) (b : fiber s (tupleBase p (n+1)) x) (i : Fin (n+1)) :
    (tuplePerm s p h x b) i =
      Finite.equivFinOfCardEq (h x) (tupleEquiv s p (n+1) x b i) := rfl

/-- Global ordered splitting frame of a constant-degree proper étale cover. -/
def fullFrame : Frame s p where
  base := tupleSpace p (n+1)
  g := tupleBase p (n+1)
  proper := inferInstance
  etale := inferInstance
  size := n+1
  u := tupleEntry p
  over := tupleEntry_over p
  enumerates := by
    intro b e he
    let x := (tupleBase p (n+1)).pt b
    let b' : fiber s (tupleBase p (n+1)) x := ⟨b, rfl⟩
    let e' : fiber s p x := ⟨e, he⟩
    let σ := tuplePerm s p h x b'
    let t := Finite.equivFinOfCardEq (h x)
    have hiff (i : Fin (n+1)) : (tupleEntry p i).pt b = e ↔ σ i = t e' := by
      rw [show σ i = t (tupleEquiv s p (n+1) x b' i) from rfl, t.injective.eq_iff]
      exact ⟨fun hi => Subtype.ext hi, fun hi => congrArg Subtype.val hi⟩
    exact ⟨σ.symm (t e'), (hiff _).mpr (σ.apply_symm_apply _),
      fun i hi => σ.injective (((hiff i).mp hi).trans (σ.apply_symm_apply _).symm)⟩

instance proper_fullFrame_u (i : Fin (n+1)) : IsProper ((fullFrame s p h).u i).hom :=
  proper_tupleEntry p i

instance etale_fullFrame_u (i : Fin (n+1)) : Etale ((fullFrame s p h).u i).hom :=
  etale_tupleEntry p i

theorem card_fullFrame_g (x : X.pt s) :
    Nat.card (fiber s (fullFrame s p h).g x) = (n+1).factorial := by
  change Nat.card (fiber s (tupleBase p (n+1)) x) = _
  rw [Nat.card_congr (tuplePerm s p h x), Nat.card_eq_fintype_card,
    Fintype.card_perm, Fintype.card_fin]

theorem surjective_fullFrame_g :
    Function.Surjective ((fullFrame s p h).g.pt (s := s)) := by
  intro x
  exact ⟨_, ((tuplePerm s p h x).symm 1).property⟩

/-- A fibre of evaluation at a specified index is the set of full tuples
over the common base point whose corresponding permutation has a prescribed value. -/
def entryFiberPerm (i : Fin (n+1)) (y : E.pt s) :
    fiber s ((fullFrame s p h).u i) y ≃
      {σ : Equiv.Perm (Fin (n+1)) // σ i =
        Finite.equivFinOfCardEq (h (p.pt y)) (⟨y,rfl⟩ : fiber s p (p.pt y))} := by
  let x := p.pt y
  let a := tupleBase p (n+1)
  let t := tupleEntry p i
  let e : fiber s t y ≃ {b : fiber s a x // t.pt b.val = y} :=
    { toFun := fun b => ⟨⟨b.val, by
        change (tupleBase p (n+1)).pt b.val = p.pt y
        rw [← tupleEntry_over p i, SFT.pt_comp, b.property]⟩, b.property⟩
      invFun := fun b => ⟨b.val.val, b.property⟩
      left_inv := fun b => rfl
      right_inv := fun b => rfl }
  refine e.trans (Equiv.subtypeEquiv (tuplePerm s p h x) ?_)
  intro b
  rw [tuplePerm_apply, (Finite.equivFinOfCardEq (h x)).injective.eq_iff]
  exact ⟨fun hb => Subtype.ext hb, fun hb => congrArg Subtype.val hb⟩

private theorem card_perm_fix (i j : Fin (n+1)) :
    Nat.card {σ : Equiv.Perm (Fin (n+1)) // σ i = j} = n.factorial := by
  let e := (Equiv.equivCongr (Equiv.swap 0 i) (Equiv.refl (Fin (n+1)))).trans
    Equiv.Perm.decomposeFin
  have he (σ : Equiv.Perm (Fin (n+1))) : (e σ).1 = σ i := by
    let τ := (Equiv.equivCongr (Equiv.swap 0 i) (Equiv.refl (Fin (n+1)))) σ
    have hz := Equiv.Perm.decomposeFin_symm_apply_zero
      (Equiv.Perm.decomposeFin τ).1 (Equiv.Perm.decomposeFin τ).2
    rw [Prod.mk.eta, Equiv.symm_apply_apply] at hz
    exact hz.symm.trans (congrArg σ (by simp))
  let f : {σ : Equiv.Perm (Fin (n+1)) // σ i = j} ≃
      {z : Fin (n+1) × Equiv.Perm (Fin n) // z.1 = j} :=
    e.subtypeEquiv (fun σ => by rw [he])
  let g : {z : Fin (n+1) × Equiv.Perm (Fin n) // z.1 = j} ≃ Equiv.Perm (Fin n) :=
    { toFun := fun z => z.val.2
      invFun := fun σ => ⟨(j, σ), rfl⟩
      left_inv := fun z => Subtype.ext (Prod.ext z.property.symm rfl)
      right_inv := fun σ => rfl }
  rw [Nat.card_congr (f.trans g), Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

theorem card_fullFrame_u (i : Fin (n+1)) (y : E.pt s) :
    Nat.card (fiber s ((fullFrame s p h).u i) y) = n.factorial := by
  rw [Nat.card_congr (entryFiberPerm s p h i y)]
  exact card_perm_fix i _

theorem surjective_fullFrame_u (i : Fin (n+1)) :
    Function.Surjective (((fullFrame s p h).u i).pt (s := s)) := by
  intro y
  obtain ⟨b, hb⟩ := (Nat.card_pos_iff.mp
    ((card_fullFrame_u s p h i y).symm ▸ Nat.factorial_pos n :
      0 < Nat.card (fiber s ((fullFrame s p h).u i) y))).1.some
  exact ⟨b, hb⟩

end StackMHS.Betti.FiniteTransfer
