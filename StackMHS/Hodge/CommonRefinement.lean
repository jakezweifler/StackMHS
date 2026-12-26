module

public import StackMHS.Hodge.Bisimplicial
public import StackMHS.Descent.CommonRefinement

/-!
# Comparing simplicial presentations through a common refinement

Two augmented rows with transposed underlying bisimplicial schemes
give an isomorphism of mixed Hodge structures if their comparisons are
bijective on rational cohomology. The isomorphism is natural for maps of
the common diagrams and reverses when the two presentations are swapped.
For surjective étale Čech nerves the bijectivity hypotheses are theorems.
A cocycle for three presentations still requires compatible diagrams.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent StackMHS.Descent.Bisimplicial
open StackMHS.Descent.SimplicialCell (stableLevel)
open SimplicialObject.Augmented (drop point)
open scoped Simplicial

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)
    (X Y : SimplicialObject (SimplicialObject.Augmented (SchFT K)))
    (e : (X ⋙ drop).flip ≅ Y ⋙ drop)
    (hx : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X))
    (hy : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i Y))

/-- Strictness supplies the filtered inverse on the receiving side. -/
def refinementMap (hx : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X)) :
    MHS.Hom (simplicialMHS s i (Y ⋙ point)) (simplicialMHS s i (X ⋙ point)) :=
  let n := stableLevel 0 i
  ((cellPull s i (augmentation X n n)).inverse hx).comp
    ((cellPull s i (commonIso n X Y e).hom).comp (cellPull s i (augmentation Y n n)))

include hy in
theorem refinementMap_linear :
    (refinementMap s i X Y e hx).toLinearMap =
      (transferS X Y e (SFT.anFunctor (Sp.pt s)) ℚ i hx hy).toLinearMap := rfl

/-- The comparison in MHSCat, with explicit reversal as inverse. -/
def refinementIso (hx : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X))
    (hy : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i Y)) :
    (simplicialFunctor s i).obj (op (Y ⋙ point)) ≅
      (simplicialFunctor s i).obj (op (X ⋙ point)) where
  hom := MHSCat.ofHom (refinementMap s i X Y e hx)
  inv := MHSCat.ofHom (refinementMap s i Y X (reverse X Y e) hy)
  hom_inv_id := by
    let t := transferS X Y e (SFT.anFunctor (Sp.pt s)) ℚ i hx hy
    apply MHSCat.hom_ext
    refine LinearMap.ext fun y => ?_
    change transferS Y X (reverse X Y e) (SFT.anFunctor (Sp.pt s)) ℚ i hy hx (t y) = y
    rw [← transferS_symm]
    exact t.symm_apply_apply y
  inv_hom_id := by
    let t := transferS X Y e (SFT.anFunctor (Sp.pt s)) ℚ i hx hy
    apply MHSCat.hom_ext
    refine LinearMap.ext fun x => ?_
    change t (transferS Y X (reverse X Y e) (SFT.anFunctor (Sp.pt s)) ℚ i hy hx x) = x
    rw [← transferS_symm]
    exact t.apply_symm_apply x

theorem refinementIso_symm :
    (refinementIso s i X Y e hx hy).symm =
      refinementIso s i Y X (reverse X Y e) hy hx := Iso.ext rfl

theorem refinementIso_natural
    {X' Y' : SimplicialObject (SimplicialObject.Augmented (SchFT K))}
    (e' : (X' ⋙ drop).flip ≅ Y' ⋙ drop) (f : X ⟶ X') (g : Y ⟶ Y')
    (h : (flipFunctor _ _ _).map (Functor.whiskerRight f drop) ≫ e'.hom =
      e.hom ≫ Functor.whiskerRight g drop)
    (hx' : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X'))
    (hy' : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i Y')) :
    (refinementIso s i X' Y' e' hx' hy').hom ≫
        (simplicialFunctor s i).map (Functor.whiskerRight f point).op =
      (simplicialFunctor s i).map (Functor.whiskerRight g point).op ≫
        (refinementIso s i X Y e hx hy).hom :=
  MHSCat.hom_ext (LinearMap.ext
    (transferS_natural (SFT.anFunctor (Sp.pt s)) ℚ i e e' f g h hx hy hx' hy'))

/-- Only the two rowwise Čech presentations, their compatibility, and
the geometric conditions on the covers are required. -/
def etaleRefinementIso (p q : ℕ → Arrow (SchFT K))
    [∀ n, Surjective (p n).hom.hom] [∀ n, Etale (p n).hom.hom]
    [∀ n, Surjective (q n).hom.hom] [∀ n, Etale (q n).hom.hom]
    (ep : ∀ n : ℕ, X _⦋n⦌ ≅ (p n).augmentedCechNerve)
    (eq : ∀ n : ℕ, Y _⦋n⦌ ≅ (q n).augmentedCechNerve) :
    (simplicialFunctor s i).obj (op (Y ⋙ point)) ≅
      (simplicialFunctor s i).obj (op (X ⋙ point)) :=
  refinementIso s i X Y e
    (bijective_of_etale (Sp.pt s) ℚ i X p ep) (bijective_of_etale (Sp.pt s) ℚ i Y q eq)

end StackMHS.Betti
