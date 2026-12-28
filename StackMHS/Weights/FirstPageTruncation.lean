module

public import StackMHS.Weights.Abutment
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.Embedding.TruncGEHomology

/-!
# Changing a first page in a finite range

A truncated geometric tower has additional edge terms. To replace a
row by a quasi-isomorphic complex, use good truncations at the cut.
The inside retains the cycles at the last index and the outside retains
the cokernel at the next index. Their direct sum has the desired homology
at *every* index, without picking a splitting of any mixed Hodge structure.
Only the interior is used to read off the geometric first page.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace StackMHS.Weights.FirstPage

section
variable {I : Type*} (c : ComplexShape I) (P : I → Prop)

def subshape : ComplexShape {i // P i} where
  Rel i j := c.Rel i.val j.val
  next_eq h h' := Subtype.ext (c.next_eq h h')
  prev_eq h h' := Subtype.ext (c.prev_eq h h')

def embedding : (subshape c P).Embedding c :=
  ComplexShape.Embedding.mk' _ _ Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)

instance : (embedding c P).IsRelIff := ⟨fun _ _ h => h⟩
end

abbrev horizontal := ComplexShape.spectralSequenceNat (1, 0)

def inside (l : ℕ) (i : ℕ × ℕ) : Prop := i.1 + i.2 ≤ l

abbrev lower (l : ℕ) := embedding horizontal (inside l)
abbrev upper (l : ℕ) := embedding horizontal (fun i => ¬ inside l i)

lemma step {i j : ℕ × ℕ} (h : horizontal.Rel i j) : i.1 + i.2 + 1 = j.1 + j.2 := by
  have h₁ : (i.1 : ℤ) + 1 = j.1 := h.1
  have h₂ : (i.2 : ℤ) + 0 = j.2 := h.2
  omega

instance (l : ℕ) : (lower l).IsTruncLE where
  mem_prev {i j} h := by
    have h₁ := step h
    change i.1 + i.2 + 1 = j.val.1 + j.val.2 at h₁
    have : j.val.1 + j.val.2 ≤ l := j.property
    exact ⟨⟨i, show i.1 + i.2 ≤ l by omega⟩, rfl⟩

instance (l : ℕ) : (upper l).IsTruncGE where
  mem_next {i j} h := by
    have h₁ := step h
    change i.val.1 + i.val.2 + 1 = j.1 + j.2 at h₁
    have : ¬ i.val.1 + i.val.2 ≤ l := i.property
    exact ⟨⟨j, show ¬ j.1 + j.2 ≤ l by omega⟩, rfl⟩

section Biproduct
variable {D C : Type*} [Category* D] [Category* C] [Preadditive D] [Preadditive C]
    (F : D ⥤ C) [F.Additive] (A B : D) [HasBinaryBiproduct A B]

def fstIso (h : IsZero (F.obj B)) : F.obj (A ⊞ B) ≅ F.obj A where
  hom := F.map biprod.fst
  inv := F.map biprod.inl
  hom_inv_id := by
    have t := congrArg (fun f => F.map f) (biprod.total (X := A) (Y := B))
    rw [F.map_add, F.map_comp, F.map_comp, h.eq_of_tgt (F.map biprod.snd) 0,
      zero_comp, add_zero, F.map_id] at t
    exact t
  inv_hom_id := by rw [← F.map_comp, biprod.inl_fst, F.map_id]

def sndIso (h : IsZero (F.obj A)) : F.obj (A ⊞ B) ≅ F.obj B where
  hom := F.map biprod.snd
  inv := F.map biprod.inr
  hom_inv_id := by
    have t := congrArg (fun f => F.map f) (biprod.total (X := A) (Y := B))
    rw [F.map_add, F.map_comp, F.map_comp, h.eq_of_tgt (F.map biprod.fst) 0,
      zero_comp, zero_add, F.map_id] at t
    exact t
  inv_hom_id := by rw [← F.map_comp, biprod.inr_snd, F.map_id]

end Biproduct

variable {C : Type*} [Category* C] [Abelian C] (K L : HomologicalComplex C horizontal) (l : ℕ)

/-- Use K through total degree l and L beyond l, with good truncations
at the two endpoints of the cut. -/
abbrev splice := K.truncLE (lower l) ⊞ L.truncGE (upper l)

lemma outside_zero (i : ℕ × ℕ) (h : inside l i) :
    IsZero ((L.truncGE (upper l)).X i) := by
  apply isZero_X_of_isStrictlySupported _ (upper l)
  rintro ⟨j, hj⟩ e
  exact hj ((show j = i from e).symm ▸ h)

/-- Homology on the retained side. -/
def lowerHomology (i : ℕ × ℕ) (h : inside l i) :
    (splice K L l).homology i ≅ K.homology i := by
  have : QuasiIsoAt (K.ιTruncLE (lower l)) i :=
    K.quasiIsoAt_ιTruncLE (lower l) (j := ⟨i,h⟩) rfl
  exact fstIso (homologyFunctor C horizontal i) _ _
    ((L.truncGE (upper l)).exactAt_of_isSupported (upper l) i (by
      rintro ⟨j, hj⟩ e
      exact hj ((show j = i from e).symm ▸ h))).isZero_homology ≪≫
    isoOfQuasiIsoAt (K.ιTruncLE (lower l)) i

/-- Homology on the complementary side. -/
def upperHomology (i : ℕ × ℕ) (h : ¬ inside l i) :
    (splice K L l).homology i ≅ L.homology i := by
  have : QuasiIsoAt (L.πTruncGE (upper l)) i :=
    L.quasiIsoAt_πTruncGE (upper l) (j := ⟨i,h⟩) rfl
  exact sndIso (homologyFunctor C horizontal i) _ _
    ((K.truncLE (lower l)).exactAt_of_isSupported (lower l) i (by
      rintro ⟨j, hj⟩ e
      exact h ((show j = i from e) ▸ hj))).isZero_homology ≪≫
    (isoOfQuasiIsoAt (L.πTruncGE (upper l)) i).symm

lemma inclusion_iso (i : ℕ × ℕ) (h : i.1 + i.2 < l) :
    IsIso ((K.ιTruncLE (lower l)).f i) := by
  let j : {i // inside l i} := ⟨i, h.le⟩
  have ht : ¬ (lower l).BoundaryLE j := by
    intro H
    apply H.2 ⟨(i.1 + 1, i.2), show i.1 + 1 + i.2 ≤ l by omega⟩
    change (i.1 : ℤ) + 1 = ↑(i.1 + 1) ∧ (i.2 : ℤ) + 0 = i.2
    omega
  have : IsIso ((K.op.πTruncGE (lower l).op).f i) := by
    unfold πTruncGE
    rw [(lower l).op.isIso_liftExtend_f_iff _ _ (show (lower l).op.f j = i from rfl)]
    exact K.op.isIso_restrictionToTruncGE' (lower l).op j (by simpa using ht)
  exact inferInstanceAs (IsIso ((K.op.πTruncGE (lower l).op).f i).unop)

def projection : splice K L l ⟶ K := biprod.fst ≫ K.ιTruncLE (lower l)

def interior (i : ℕ × ℕ) (h : i.1 + i.2 < l) :
    (splice K L l).X i ≅ K.X i :=
  have := inclusion_iso K l i h
  fstIso (eval C horizontal i) _ _ (outside_zero L l i h.le) ≪≫
    asIso ((K.ιTruncLE (lower l)).f i)

theorem interior_hom (i : ℕ × ℕ) (h : i.1 + i.2 < l) :
    (interior K L l i h).hom = (projection K L l).f i := rfl

end StackMHS.Weights.FirstPage
