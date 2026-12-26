module

public import StackMHS.Descent.Transpose
public import StackMHS.Descent.BisimplicialBetti

/-!
# Comparison through a common bisimplicial refinement

Two augmented simplicial diagrams whose underlying bisimplicial objects
are identified after transposition give comparison maps to one common
finite cell. If all augmented rows satisfy descent, both maps are
isomorphisms on stable singular cohomology. This gives a canonical
transfer for a specified comparison diagram, compatible with maps of
such diagrams. Constructing the diagram for two atlases is a separate step.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell (stableLevel)
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

universe u v

namespace StackMHS.Descent.Bisimplicial

variable {C : Type u} [Category.{v} C] (n : ℕ)
    (X Y : SimplicialObject (SimplicialObject.Augmented C))
    (e : (X ⋙ drop).flip ≅ Y ⋙ drop)

/-- The underlying two rectangles agree after signed transposition. -/
def commonIso : obj n n (X ⋙ drop) ≅ obj n n (Y ⋙ drop) :=
  (transpose n n (X ⋙ drop)).trans ((functor C n n).mapIso e)

theorem commonIso_hom :
    (commonIso n X Y e).hom = (transpose n n (X ⋙ drop)).hom ≫ map n n e.hom := rfl

/-- Reverse the identification of the two underlying bisimplicial objects. -/
def reverse : (Y ⋙ drop).flip ≅ X ⋙ drop := (flipFunctor _ _ _).mapIso e.symm

theorem commonIso_inv :
    (commonIso n X Y e).inv = (commonIso n Y X (reverse X Y e)).hom := by
  change map n n e.inv ≫ (transpose n n (X ⋙ drop)).inv = _
  rw [transpose_inv, transpose_natural]
  rfl

theorem commonIso_natural {X Y X' Y' : SimplicialObject (SimplicialObject.Augmented C)}
    (e : (X ⋙ drop).flip ≅ Y ⋙ drop) (e' : (X' ⋙ drop).flip ≅ Y' ⋙ drop)
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : (flipFunctor _ _ _).map (Functor.whiskerRight f drop) ≫ e'.hom =
      e.hom ≫ Functor.whiskerRight g drop) :
    map n n (Functor.whiskerRight f drop) ≫ (commonIso n X' Y' e').hom =
      (commonIso n X Y e).hom ≫ map n n (Functor.whiskerRight g drop) := by
  rw [commonIso_hom, commonIso_hom, ← Category.assoc, transpose_natural,
    Category.assoc, ← map_comp, h, map_comp, Category.assoc]

variable (F : C ⥤ TopCat.{0}) (R : Type) [Ring R] (a : ℤ)

/-- Identify the two cohomology groups by pulling back the second presentation
to the first through the chosen common refinement. -/
def transferS
    (hx : Function.Bijective (comparisonS F R a X))
    (hy : Function.Bijective (comparisonS F R a Y)) :
    SimplicialBetti.HS F R (Y ⋙ point) a ≃ₗ[R] SimplicialBetti.HS F R (X ⋙ point) a :=
  (LinearEquiv.ofBijective _ hy).trans
    ((Cell.pullSIso F R a (commonIso (stableLevel 0 a) X Y e)).trans
      (LinearEquiv.ofBijective _ hx).symm)

/-- Characterize the transfer by its value on the common refinement. -/
theorem comparisonS_transferS
    (hx : Function.Bijective (comparisonS F R a X))
    (hy : Function.Bijective (comparisonS F R a Y))
    (y : SimplicialBetti.HS F R (Y ⋙ point) a) :
    comparisonS F R a X (transferS X Y e F R a hx hy y) =
      Cell.pullS F R a (commonIso (stableLevel 0 a) X Y e).hom (comparisonS F R a Y y) :=
  (LinearEquiv.ofBijective _ hx).apply_symm_apply _

/-- The two transfers attached to opposite presentations are inverse. -/
theorem transferS_symm
    (hx : Function.Bijective (comparisonS F R a X))
    (hy : Function.Bijective (comparisonS F R a Y)) :
    (transferS X Y e F R a hx hy).symm = transferS Y X (reverse X Y e) F R a hy hx := by
  ext x
  apply hy.1
  rw [comparisonS_transferS, ← commonIso_inv]
  exact (LinearEquiv.ofBijective _ hy).apply_symm_apply _

theorem transferS_natural {X Y X' Y' : SimplicialObject (SimplicialObject.Augmented C)}
    (e : (X ⋙ drop).flip ≅ Y ⋙ drop) (e' : (X' ⋙ drop).flip ≅ Y' ⋙ drop)
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : (flipFunctor _ _ _).map (Functor.whiskerRight f drop) ≫ e'.hom =
      e.hom ≫ Functor.whiskerRight g drop)
    (hx : Function.Bijective (comparisonS F R a X))
    (hy : Function.Bijective (comparisonS F R a Y))
    (hx' : Function.Bijective (comparisonS F R a X'))
    (hy' : Function.Bijective (comparisonS F R a Y'))
    (y : SimplicialBetti.HS F R (Y' ⋙ point) a) :
    SimplicialBetti.pullS F R a (Functor.whiskerRight f point)
      (transferS X' Y' e' F R a hx' hy' y) =
      transferS X Y e F R a hx hy
        (SimplicialBetti.pullS F R a (Functor.whiskerRight g point) y) := by
  apply hx.1
  rw [← comparisonS_natural, comparisonS_transferS, comparisonS_transferS,
    ← comparisonS_natural, pullS, pullS, ← Cell.pullS_comp_apply, ← Cell.pullS_comp_apply,
    commonIso_natural _ e e' f g h]

end StackMHS.Descent.Bisimplicial
