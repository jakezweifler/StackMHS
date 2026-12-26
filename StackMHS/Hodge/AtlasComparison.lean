module

public import StackMHS.Hodge.Scheme
public import StackMHS.Descent.AtlasScheme

/-!
# Comparison and cocycle for simplicial presentations

Two presentations with a common rectangle of smooth surjective Čech
nerves have canonically isomorphic stable mixed Hodge structures for
that rectangle. A compatible triple of such rectangles gives a cocycle.
The third presentation may have two different models connected by a
simplicial morphism. Its cohomology map is then necessarily invertible.

These are the scheme diagrams required of an atlas comparison. Constructing
them for a particular stack is a separate geometric step.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open SimplicialObject.Augmented (drop point)
open StackMHS.Descent StackMHS.Descent.Trisimplicial
open StackMHS.Descent.Bisimplicial (changeAug changeExchange reverse)
open scoped Simplicial

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

/-- The MHS comparison determined by a common rectangle. -/
def atlasComparison (X Y : Rows (SchFT K)) (e : (X ⋙ drop).flip ≅ Y ⋙ drop)
    (hx : SmoothRows X) (hy : SmoothRows Y) :
    (simplicialCohomology s i).obj (op (Y ⋙ point)) ≅
      (simplicialCohomology s i).obj (op (X ⋙ point)) :=
  refinementIso s i X Y e (hx.bijective (Sp.pt s) ℚ i) (hy.bijective (Sp.pt s) ℚ i)

theorem atlasComparison_linear (X Y : Rows (SchFT K)) (e : (X ⋙ drop).flip ≅ Y ⋙ drop)
    (hx : SmoothRows X) (hy : SmoothRows Y) :
    (MHSCat.hom (atlasComparison s i X Y e hx hy).hom).toLinearMap =
      (smoothTransfer (Sp.pt s) ℚ i X Y e hx hy).toLinearMap := rfl

theorem atlasComparison_symm (X Y : Rows (SchFT K)) (e : (X ⋙ drop).flip ≅ Y ⋙ drop)
    (hx : SmoothRows X) (hy : SmoothRows Y) :
    (atlasComparison s i X Y e hx hy).symm =
      atlasComparison s i Y X (reverse X Y e) hy hx := Iso.ext rfl

theorem atlasComparison_natural {X Y X' Y' : Rows (SchFT K)}
    (e : (X ⋙ drop).flip ≅ Y ⋙ drop) (e' : (X' ⋙ drop).flip ≅ Y' ⋙ drop)
    (f : X ⟶ X') (g : Y ⟶ Y')
    (h : (flipFunctor _ _ _).map (Functor.whiskerRight f drop) ≫ e'.hom =
      e.hom ≫ Functor.whiskerRight g drop)
    (hx : SmoothRows X) (hy : SmoothRows Y) (hx' : SmoothRows X') (hy' : SmoothRows Y') :
    (atlasComparison s i X' Y' e' hx' hy').hom ≫
        (simplicialCohomology s i).map (Functor.whiskerRight f point).op =
      (simplicialCohomology s i).map (Functor.whiskerRight g point).op ≫
        (atlasComparison s i X Y e hx hy).hom :=
  MHSCat.hom_ext (LinearMap.ext
    (smoothTransfer_natural (Sp.pt s) ℚ i e e' f g h hx hy hx' hy'))

variable (T U : Cube (SchFT K)) (e : (T ⋙ drop).flip ≅ U ⋙ drop)
    (X Z : Rows (SchFT K))
    (x : ((T ⋙ point) ⋙ drop).flip ≅ X ⋙ drop)
    (z : ((U ⋙ point) ⋙ drop).flip ≅ Z ⋙ drop)
    (q : X ⋙ point ⟶ Z ⋙ point)
    (h : VertexCommutes T U e X Z x z q)
    (ht : SmoothRows (T ⋙ point)) (hx : SmoothRows X)
    (hu : SmoothRows (U ⋙ point)) (hz : SmoothRows Z)
    (hp : SmoothRows (changeAug point T)) (hb : SmoothRows (changeAug point U))
    (hw : ∀ a b : ℕ, SmoothCech (((T ⋙ drop) _⦋a⦌) _⦋b⦌))

include h hw in
/-- Commutativity on a compatible cube, in the category of MHS. -/
theorem atlasComparison_cocycle :
    (simplicialCohomology s i).map q.op ≫ (atlasComparison s i (T ⋙ point) X x ht hx).hom =
      (atlasComparison s i (U ⋙ point) Z z hu hz).hom ≫
        (atlasComparison s i (changeAug point T) (changeAug point U)
          (changeExchange point T U e) hp hb).hom :=
  MHSCat.hom_ext (smoothTransfer_cocycle (Sp.pt s) ℚ i T U e X Z x z q h ht hx hu hz hp hb hw)

include h ht hx hu hz hp hb hw

theorem atlasComparison_isIso : IsIso ((simplicialCohomology s i).map q.op) :=
  (MHSCat.isIso_iff_bijective _).mpr
    (bijective_pullB (Sp.pt s) ℚ i T U e X Z x z q h ht hx hu hz hp hb hw)

theorem atlasComparison_independent (q' : X ⋙ point ⟶ Z ⋙ point)
    (h' : VertexCommutes T U e X Z x z q') :
    (simplicialCohomology s i).map q.op = (simplicialCohomology s i).map q'.op :=
  MHSCat.hom_ext (pullB_independent (Sp.pt s) ℚ i T U e X Z x z q h ht hx hu hz hp hb hw q' h')

end StackMHS.Betti
