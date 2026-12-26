module

public import StackMHS.Descent.TrisimplicialDescent

/-!
# Cocycle of comparison through three presentations

Start with a cube of three presentations, with augmented rows in the
last direction and compatible augmentations along the first two.
The projections to its three sides compare the cohomology of the
three pair diagrams. If each pair computes both of its presentations
and the map from the (1,2)-rectangle to the cube is injective, then
the direct transfer from 3 to 1 equals transfer via 2.

The proof does not require an object representing the common base,
nor descent for a map to this base. Constructing the diagrams for
an actual stack still requires a geometric argument.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe u v
namespace StackMHS.Descent.Trisimplicial

open SimplicialCell (stableLevel stableLevel_le)
open Bisimplicial (changeAug changeExchange comparisonS transferS augmentation toSecond)

variable {C : Type u} [Category.{v} C] (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)
    (T U : Cube C) (e : (T ⋙ drop).flip ≅ U ⋙ drop)
    (X Z : Rows C)
    (x : ((T ⋙ point) ⋙ drop).flip ≅ X ⋙ drop)
    (z : ((U ⋙ point) ⋙ drop).flip ≅ Z ⋙ drop)
    (q : X ⋙ point ⟶ Z ⋙ point)
    (h : VertexCommutes T U e X Z x z q)

variable (ht : Function.Bijective (comparisonS F R a (T ⋙ point)))
    (hx : Function.Bijective (comparisonS F R a X))
    (hu : Function.Bijective (comparisonS F R a (U ⋙ point)))
    (hz : Function.Bijective (comparisonS F R a Z))
    (hp : Function.Bijective (comparisonS F R a (changeAug point T)))
    (hb : Function.Bijective (comparisonS F R a (changeAug point U)))

include h

/-- The cocycle at a class, with injectivity on the one required projection. -/
theorem transfer_triangle
    (hw : Function.Injective (Cell.pullS F R a (omitLast (stableLevel 0 a) (T ⋙ drop))))
    (w : SimplicialBetti.HS F R (Z ⋙ point) a) :
    transferS (T ⋙ point) X x F R a ht hx (SimplicialBetti.pullS F R a q w) =
      transferS (changeAug point T) (changeAug point U) (changeExchange point T U e)
        F R a hp hb (transferS (U ⋙ point) Z z F R a hu hz w) := by
  let n := stableLevel 0 a
  apply hp.1
  have step := triangle F R a
    (augmentation (T ⋙ point) n n) (toSecond n (T ⋙ point) X x)
    (augmentation (U ⋙ point) n n) (toSecond n (U ⋙ point) Z z)
    (augmentation (changeAug point T) n n)
    (toSecond n (changeAug point T) (changeAug point U) (changeExchange point T U e))
    (SimplicialCell.map n q) (omitMiddle n T) (omitFirst n T U e) (omitLast n (T ⋙ drop))
    (first_square n T) (second_square n T U e) (third_square n T U e X Z x z q h)
    hw
    (transferS (T ⋙ point) X x F R a ht hx (SimplicialBetti.pullS F R a q w))
    (transferS (U ⋙ point) Z z F R a hu hz w) w
    (transfer_eq F R a (T ⋙ point) X x ht hx (SimplicialBetti.pullS F R a q w))
    (transfer_eq F R a (U ⋙ point) Z z hu hz w)
  exact step.trans (transfer_eq F R a (changeAug point T) (changeAug point U)
    (changeExchange point T U e) hp hb (transferS (U ⋙ point) Z z F R a hu hz w)).symm

/-- The cocycle as an equality of R-linear maps. Ordinary row descent
over the (1,2)-rectangle suffices to discharge the injectivity condition. -/
theorem transfer_cocycle
    (hw : ∀ i j : ℕ, ∀ b : ℤ, Function.Bijective
      (SimplicialBetti.comparisonS F R b (((T ⋙ drop) _⦋i⦌) _⦋j⦌))) :
    (transferS (T ⋙ point) X x F R a ht hx).toLinearMap.comp
      (SimplicialBetti.pullS F R a q) =
    (transferS (changeAug point T) (changeAug point U) (changeExchange point T U e)
      F R a hp hb).toLinearMap.comp (transferS (U ⋙ point) Z z F R a hu hz).toLinearMap := by
  have ha : a < (stableLevel 0 a : ℤ) := by
    have := (stableLevel_le (b := 0) (a := a)).mp (le_refl _)
    omega
  exact LinearMap.ext (transfer_triangle F R a T U e X Z x z q h ht hx hu hz hp hb
    (bijective_omitLast F R a (T ⋙ drop) ha hw).1)

end StackMHS.Descent.Trisimplicial
