module

public import StackMHS.Boundary.AtlasVertices
public import StackMHS.Boundary.DivisorArrow
public import StackMHS.Descent.CechBaseChange

/-!
# The boundary and its normalization above a scheme groupoid

In the atlas direction the two maps from the normalization to the
divisor and from the divisor to the ambient are Cartesian. The Čech
nerve in the other direction resolves the divisor, including strata
on which branches have monodromy.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Divisors
open scoped Simplicial

namespace StackMHS.Boundary.NCAtlas

open Descent

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]

scoped instance ambient_etale {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    Etale (A.ambient.map f).hom := Groupoid.etale_map A.groupoid f

abbrev inclusion (i : SimplexCategoryᵒᵖ) := (A.ambient.obj i).closedImm (A.ideal i)

/-- The finite unramified surjection in each simplicial degree. -/
abbrev normalizationAt (i : SimplexCategoryᵒᵖ) :=
  cover (A.ambient.obj i) (A.ideal i) (A.ideal_nc i)

abbrev transition {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    A.normalizationAt i ⟶ A.normalizationAt j :=
  coverMap (A.ideal_nc i) (A.ideal_nc j) (A.ambient.map f) (A.comap_ideal f)

@[reassoc] theorem transition_closed {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    (A.transition f).right ≫ A.inclusion j = A.inclusion i ≫ A.ambient.map f :=
  (coverMap_closed (A.ideal_nc i) (A.ideal_nc j) _ (A.comap_ideal f)).w.symm

/-- Simplicial normalization as an arrow of separated finite-type schemes. -/
def normalization : SimplicialObject (Arrow (SchFT K)) where
  obj := A.normalizationAt
  map f := A.transition f
  map_id i := by
    symm
    apply coverMap_unique
    rw [Arrow.id_right, Category.id_comp, A.ambient.map_id, Category.comp_id]
  map_comp f g := by
    symm
    apply coverMap_unique
    rw [Arrow.comp_right, Category.assoc, transition_closed, transition_closed_assoc,
      A.ambient.map_comp]

scoped instance normalization_finite (n : ℕ) : IsFinite (A.normalization _⦋n⦌).hom.hom :=
  finite_cover _ _ (A.ideal_nc _)

scoped instance normalization_unramified (n : ℕ) :
    Unramified (A.normalization _⦋n⦌).hom.hom :=
  unramified_cover _ _ (A.ideal_nc _)

scoped instance normalization_surjective (n : ℕ) :
    Surjective (A.normalization _⦋n⦌).hom.hom :=
  surjective_cover _ _ (A.ideal_nc _)

/-- The simplicial closed subspace defined by the invariant ideal. -/
abbrev closed : SimplicialObject (SchFT K) := A.normalization ⋙ Arrow.rightFunc

def immersion : A.closed ⟶ A.ambient where
  app := A.inclusion
  naturality _ _ f := A.transition_closed f

/-- The actual arrow used in simplicial relative cohomology. -/
abbrev pair := Arrow.mk A.immersion

theorem closed_cartesian {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback (A.immersion.app i) (A.closed.map f) (A.ambient.map f) (A.immersion.app j) :=
  coverMap_closed (A.ideal_nc i) (A.ideal_nc j) _ (A.comap_ideal f)

theorem cover_cartesian {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback (A.normalization.obj i).hom (A.normalization.map f).left
      (A.closed.map f) (A.normalization.obj j).hom :=
  coverMap_cartesian (A.ideal_nc i) (A.ideal_nc j) _ (A.comap_ideal f)

/-- First vary the nonempty tuple of branches, then the atlas simplex. -/
abbrev resolution : SimplicialObject (SimplicialObject (SchFT K)) :=
  (A.normalization ⋙ SimplicialObject.cechNerve).flip

def toClosed (p : SimplexCategoryᵒᵖ) : A.resolution.obj p ⟶ A.closed where
  app i := CechBaseChange.base (A.normalization.obj i).hom p
  naturality _ _ f := CechBaseChange.changeBase_base p (A.cover_cartesian f)

abbrev toAmbient (p : SimplexCategoryᵒᵖ) := A.toClosed p ≫ A.immersion

theorem toClosed_cartesian (p : SimplexCategoryᵒᵖ) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback ((A.toClosed p).app i) ((A.resolution.obj p).map f)
      (A.closed.map f) ((A.toClosed p).app j) :=
  CechBaseChange.isPullback p (A.cover_cartesian f)

theorem toAmbient_cartesian (p : SimplexCategoryᵒᵖ) {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    IsPullback ((A.toAmbient p).app i) ((A.resolution.obj p).map f)
      (A.ambient.map f) ((A.toAmbient p).app j) :=
  (A.toClosed_cartesian p f).paste_horiz (A.closed_cartesian f)

end StackMHS.Boundary.NCAtlas
