module

public import StackMHS.Descent.Trisimplicial

/-!
# Compatibility squares of the three projections

Three directions are numbered 1, 2, 3. Augmentation of 2 and 3
commutes by the defining naturality of an augmented map. Likewise
for 1 and 3 by signed exchange of 1 and 2. For 1 and 2 we use agreement
of the two routes at bidegree (0,0), where the two remaining directions
are both at their vertices. The Koszul sign there is positive.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ZArrow
open FreeAddCommGroup (of)
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe u v

namespace StackMHS.Descent

variable {C : Type u} [Category.{v} C]

namespace Bisimplicial

variable (n : ℕ) (X Z : Trisimplicial.Rows C) (e : (X ⋙ drop).flip ≅ Z ⋙ drop)

/-- Projection to the second simplicial direction via a presentation with
the opposite ordering of the two atlases. -/
def toSecond : obj n n (X ⋙ drop) ⟶ SimplicialCell.obj n (Z ⋙ point) :=
  (commonIso n X Z e).hom ≫ augmentation Z n n

/-- At the vertex of the first direction the projection is an ordinary
simplicial morphism. -/
def secondVertex : (X ⋙ drop) _⦋0⦌ ⟶ Z ⋙ point where
  app j := (e.hom.app j).app (op ⦋0⦌) ≫ (Z.obj j).hom.app (op ⦋0⦌)
  naturality i j f := by
    have h := congr_app (e.hom.naturality f) (op ⦋0⦌)
    simp only [NatTrans.comp_app] at h
    erw [← Category.assoc, h, Category.assoc, SimplicialObject.Augmented.w₀, Category.assoc]
    rfl

theorem toSecond_row_zero (j : Fin (n+1)) :
    (toSecond n X Z e).Row ⟨(0 : Fin (n+1)),j⟩ j
      (of ((secondVertex X Z e).app (op ⦋j.val⦌))) := by
  have h := (commonIso_hom_row n X Z e 0 j).comp (augmentation_row_zero n Z j)
  have hs : koszul (0 : Fin (n+1)) j = 1 := by simp [koszul]
  erw [hs, one_smul, of_comp_of] at h
  exact h

theorem toSecond_row_off (i j : Fin (n+1)) (hi : i ≠ 0) :
    (toSecond n X Z e).Row ⟨i,j⟩ j 0 := by
  have h := (commonIso_hom_row n X Z e i j).comp (augmentation_row_off n Z j i hi)
  erw [comp_zero] at h
  exact h

end Bisimplicial

namespace Trisimplicial

open Bisimplicial (changeAug changeExchange augmentation augmentation_row_zero
  augmentation_row_off toSecond toSecond_row_zero toSecond_row_off secondVertex)

variable (n : ℕ) (T U : Cube C) (e : (T ⋙ drop).flip ≅ U ⋙ drop)

/-- The two projections to the first atlas agree on the finite cell. -/
theorem first_square :
    omitMiddle n T ≫ augmentation (T ⋙ point) n n =
      omitLast n (T ⋙ drop) ≫ augmentation (changeAug point T) n n := by
  apply Cell.Hom.ext
  rintro ⟨⟨i,j⟩,k⟩ z
  by_cases hj : j = (0 : Fin (n+1))
  · subst j
    by_cases hk : k = (0 : Fin (n+1))
    · subst k
      have h := (omitMiddle_row_zero n T i 0).comp (augmentation_row_zero n (T ⋙ point) i)
      have h' := (omitLast_row_zero n (T ⋙ drop) i 0).comp
        (augmentation_row_zero n (changeAug point T) i)
      erw [of_comp_of, SimplicialObject.Augmented.w₀ ((T _⦋i.val⦌).hom.app (op ⦋0⦌))] at h
      have he : ((changeAug point T) _⦋i.val⦌).hom.app (op ⦋0⦌) =
          ((T _⦋i.val⦌).hom.app (op ⦋0⦌)).right := Category.comp_id _
      erw [of_comp_of, he] at h'
      exact h.unique h' z
    · have h := (omitMiddle_row_zero n T i k).comp (augmentation_row_off n (T ⋙ point) i k hk)
      have h' := (omitLast_row_off n (T ⋙ drop) i 0 k hk).comp
        (augmentation_row_zero n (changeAug point T) i)
      erw [comp_zero] at h
      erw [zero_comp] at h'
      exact h.unique h' z
  · have h := (omitMiddle_row_off n T i j k hj).comp (Bisimplicial.augmentation_row n n
      (T ⋙ point) i k)
    have h' := (omitLast_row n (T ⋙ drop) i j k).comp
      (augmentation_row_off n (changeAug point T) i j hj)
    erw [zero_comp] at h
    erw [comp_zero] at h'
    exact h.unique h' z

/-- The projections to the second atlas agree, after interchanging the
first two coordinate systems in both the cube and the rectangle. -/
theorem second_square :
    omitFirst n T U e ≫ augmentation (U ⋙ point) n n =
      omitLast n (T ⋙ drop) ≫
        toSecond n (changeAug point T) (changeAug point U) (changeExchange point T U e) := by
  erw [omitFirst, Category.assoc, first_square, ← Category.assoc, exchange_omitLast,
    Category.assoc]
  rfl

variable (X Z : Rows C)
    (x : ((T ⋙ point) ⋙ drop).flip ≅ X ⋙ drop)
    (z : ((U ⋙ point) ⋙ drop).flip ≅ Z ⋙ drop)
    (q : X ⋙ point ⟶ Z ⋙ point)

/-- The only compatibility datum between the three pairs which is not
already built into the diagrams. It concerns the third simplicial object
over the vertex of each of the first two atlases. -/
def VertexCommutes : Prop :=
  ((T _⦋0⦌).hom.app (op ⦋0⦌)).left ≫ secondVertex (T ⋙ point) X x ≫ q =
    ((e.hom.app (op ⦋0⦌)).app (op ⦋0⦌)).left ≫
      ((U _⦋0⦌).hom.app (op ⦋0⦌)).left ≫ secondVertex (U ⋙ point) Z z

/-- Compatibility of the two projections to the third atlas, at the
common vertex of the first two. -/
theorem third_origin (h : VertexCommutes T U e X Z x z q)
    (k : Fin (n+1)) (l : Fin (n+1)) :
    (omitMiddle n T ≫ toSecond n (T ⋙ point) X x ≫ SimplicialCell.map n q).f
      ⟨⟨(0 : Fin (n+1)), (0 : Fin (n+1))⟩,k⟩ l =
    (omitFirst n T U e ≫ toSecond n (U ⋙ point) Z z).f
      ⟨⟨(0 : Fin (n+1)), (0 : Fin (n+1))⟩,k⟩ l := by
  have a := (omitMiddle_row_zero n T 0 k).comp
    ((toSecond_row_zero n (T ⋙ point) X x k).comp (SimplicialCell.map_row n q k))
  have b := ((exchange_hom_row n T U e 0 0 k).comp
    (omitMiddle_row_zero n U 0 k)).comp (toSecond_row_zero n (U ⋙ point) Z z k)
  have he := congr_app h (op ⦋k.val⦌)
  simp only [NatTrans.comp_app] at he
  erw [of_comp_of, he] at a
  erw [show Bisimplicial.koszul (0 : Fin (n+1)) (0 : Fin (n+1)) = 1 from Cx.sign_zero,
    one_smul, of_comp_of,
    Category.assoc (((e.hom.app (op ⦋0⦌)).app (op ⦋0⦌)).left.app (op ⦋k.val⦌))] at b
  exact a.unique b l

private theorem row_zero_comp {A B D : Cell C} {f : A ⟶ B} {i : A.ι} {j : B.ι}
    (h : f.Row i j 0) (g : B ⟶ D) (l : D.ι) : (f ≫ g).f i l = 0 :=
  (h.comp_entry g l).trans (zero_comp _)

private theorem row_zero_entry {A B : Cell C} {f : A ⟶ B} {i : A.ι} {j : B.ι}
    (h : f.Row i j 0) (l : B.ι) : f.f i l = 0 :=
  (h.entry l).trans (zero_comp _)

/-- Compatibility of both projections to the third atlas on the entire
finite complex follows from agreement at the common vertex. -/
theorem third_square (h : VertexCommutes T U e X Z x z q) :
    omitMiddle n T ≫ toSecond n (T ⋙ point) X x ≫ SimplicialCell.map n q =
      omitFirst n T U e ≫ toSecond n (U ⋙ point) Z z := by
  apply Cell.Hom.ext
  rintro ⟨⟨i,j⟩,k⟩ l
  by_cases hi : i = (0 : Fin (n+1))
  · subst i
    by_cases hj : j = (0 : Fin (n+1))
    · subst j
      exact third_origin n T U e X Z x z q h k l
    · have b := ((exchange_hom_row n T U e 0 j k).comp
        (omitMiddle_row_zero n U j k)).comp (toSecond_row_off n (U ⋙ point) Z z j k hj)
      erw [comp_zero] at b
      exact (row_zero_comp (omitMiddle_row_off n T 0 j k hj) _ l).trans
        (row_zero_entry b l).symm
  · have b := (exchange_hom_row n T U e i j k).comp (omitMiddle_row_off n U j i k hi)
    erw [comp_zero] at b
    by_cases hj : j = (0 : Fin (n+1))
    · subst j
      have a := (omitMiddle_row_zero n T i k).comp (toSecond_row_off n (T ⋙ point) X x i k hi)
      erw [comp_zero] at a
      rw [← Category.assoc]
      exact (row_zero_comp a _ l).trans (row_zero_comp b _ l).symm
    · exact (row_zero_comp (omitMiddle_row_off n T i j k hj) _ l).trans
        (row_zero_comp b _ l).symm

end Trisimplicial
end StackMHS.Descent
