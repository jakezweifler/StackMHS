module

public import StackMHS.Descent.GroupoidSegal
public import Mathlib.CategoryTheory.Groupoid

/-!
# Face squares of a groupoid nerve

Deleting the first vertex is cartesian with respect to all later face
maps. On generalized points this inserts an initial arrow in front of a
string. For the square involving the first two faces we use division by
the first arrow of the remaining string. This step uses invertibility.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe v u v' u'

namespace StackMHS.Descent.Groupoid.Segal

variable {D : Type u} [Category.{v} D] {n : ℕ}

abbrev face (i : Fin (n+2)) (b : ComposableArrows D (n+1)) : ComposableArrows D n :=
  restrict (SimplexCategory.δ i) b

/-- The arrow from the first vertex to the first surviving vertex. -/
def step (i : Fin (n+2)) (b : ComposableArrows D (n+1)) : b.left ⟶ (face i b).left :=
  b.map (homOfLE (Fin.zero_le _))

theorem face_tail (i : Fin (n+2)) (c : ComposableArrows D (n+2)) :
    (face i.succ c).δ₀ = face i c.δ₀ :=
  congrArg (fun f : ⦋n⦌ ⟶ ⦋n+2⦌ => restrict f c) (SimplexCategory.δ_comp_δ (Fin.zero_le i))

theorem face_precomp (i : Fin (n+2)) (b : ComposableArrows D (n+1)) {Y : D} (f : Y ⟶ b.left) :
    face i.succ (b.precomp f) = (face i b).precomp (f ≫ step i b) := by
  refine ComposableArrows.ext_succ ?_ (face_tail i (b.precomp f)) ?_
  · rfl
  · cases i using Fin.cases with
    | zero =>
      change f ≫ b.map' 0 1 = 𝟙 _ ≫ (f ≫ b.map' 0 1) ≫ 𝟙 _
      simp
    | succ i =>
      change f = 𝟙 _ ≫ (f ≫ b.map (𝟙 _)) ≫ 𝟙 _
      simp
      exact (Category.comp_id f).symm

variable [IsGroupoid D]

theorem face_ext (i : Fin (n+2)) {c c' : ComposableArrows D (n+2)}
    (h : face i.succ c = face i.succ c') (ht : c.δ₀ = c'.δ₀) : c = c' := by
  obtain ⟨b, Y, f, rfl⟩ := c.precomp_surjective
  obtain ⟨b', Z, g, rfl⟩ := c'.precomp_surjective
  change b = b' at ht
  subst b'
  rw [face_precomp, face_precomp] at h
  have h₀ : Y = Z := Functor.congr_obj h 0
  subst Z
  have he : f ≫ step i b = 𝟙 _ ≫ (g ≫ step i b) ≫ 𝟙 _ :=
    Functor.congr_hom h (homOfLE (show (0 : Fin (n+2)) ≤ 1 by simp))
  rw [Category.id_comp, Category.comp_id, cancel_mono] at he
  rw [he]

theorem face_lift (i : Fin (n+2)) (a b : ComposableArrows D (n+1)) (h : a.δ₀ = face i b) :
    ∃ c : ComposableArrows D (n+2), face i.succ c = a ∧ c.δ₀ = b := by
  obtain ⟨a', Y, f, rfl⟩ := a.precomp_surjective
  change a' = face i b at h
  subst a'
  refine ⟨b.precomp (f ≫ inv (step i b)), ?_, rfl⟩
  rw [face_precomp, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- In a nerve of groupoids, deleting the first vertex gives a pullback
square with every later face, including deletion of the second vertex. -/
theorem faces_isPullback {C : Type u'} [Category.{v'} C] (X : SimplicialObject C)
    (D : C → Type u) [∀ T, Category.{v} (D T)] [∀ T, IsGroupoid (D T)]
    (e : ∀ n T, (T ⟶ X _⦋n⦌) ≃ ComposableArrows (D T) n)
    (he : ∀ {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) (T : C) (x : T ⟶ X _⦋n⦌),
      e m T (x ≫ X.map f.op) = restrict f (e n T x))
    (i : Fin (n+2)) :
    IsPullback (X.δ i.succ) (X.δ 0) (X.δ 0) (X.δ i) := by
  have hf {n : ℕ} (i : Fin (n+2)) (T : C) (x : T ⟶ X _⦋n + 1⦌) :
      e n T (x ≫ X.δ i) = face i (e (n+1) T x) := he _ _ _
  have ht {n : ℕ} (T : C) (x : T ⟶ X _⦋n + 1⦌) :
      e n T (x ≫ X.δ 0) = (e (n+1) T x).δ₀ := hf 0 T x
  refine IsPullback.mk' (X.δ_comp_δ (Fin.zero_le i)) ?_ ?_
  · intro T a b h₁ h₂
    apply (e (n+2) T).injective
    apply face_ext i
    · rw [← hf, ← hf, h₁]
    · rw [← ht, ← ht, h₂]
  · intro T a b h
    obtain ⟨c, h₁, h₂⟩ := face_lift i (e (n+1) T a) (e (n+1) T b)
      (by rw [← ht, ← hf, h])
    refine ⟨(e (n+2) T).symm c, (e (n+1) T).injective ?_, (e (n+1) T).injective ?_⟩
    · rw [hf, Equiv.apply_symm_apply, h₁]
    · rw [ht, Equiv.apply_symm_apply, h₂]

end StackMHS.Descent.Groupoid.Segal
