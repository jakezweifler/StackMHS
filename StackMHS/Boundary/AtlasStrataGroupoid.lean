module

public import StackMHS.Boundary.AtlasStrataLift

/-!
# Groupoid structure on a Cartesian simplicial scheme

Given a Cartesian map to a groupoid nerve, use the first three levels
to construct an actual groupoid scheme. The middle face of a two-simplex
composes arrows. The pullback identifying two-simplices with composable
pairs follows by pasting over the corresponding square in the nerve.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Stacks.Groupoids
open scoped Simplicial

namespace StackMHS.Descent.Groupoid.Cartesian

universe u

variable {S : Scheme.{u}} {G : GroupoidScheme S} (Z : G.GroupoidSimplicialScheme)
  {Y : SimplicialObject (Over S)} (u : Y ⟶ Z.simplicialScheme)
  (hu : ∀ {i j : SimplexCategoryᵒᵖ} (f : i ⟶ j),
    IsPullback (u.app i) (Y.map f) (Z.simplicialScheme.map f) (u.app j))

abbrev onObjects := u.app (op ⦋0⦌) ≫ Z.objectsIso.hom

abbrev onArrows := u.app (op ⦋1⦌) ≫ Z.arrowsIso.hom

include hu in
theorem srcSquare :
    IsPullback (onArrows Z u) (Y.δ (0 : Fin 2)) G.source (onObjects Z u) :=
  (hu (SimplexCategory.δ (0 : Fin 2)).op).paste_horiz
    (IsPullback.of_horiz_isIso ⟨Z.delta_one_zero.symm⟩)

include hu in
theorem tgtSquare :
    IsPullback (onArrows Z u) (Y.δ (1 : Fin 2)) G.target (onObjects Z u) :=
  (hu (SimplexCategory.δ (1 : Fin 2)).op).paste_horiz
    (IsPullback.of_horiz_isIso ⟨Z.delta_one_one.symm⟩)

theorem onIdentity :
    Y.σ (0 : Fin 1) ≫ onArrows Z u = onObjects Z u ≫ G.identity := by
  rw [onArrows, ← Category.assoc, SimplicialObject.σ_naturality,
    Category.assoc, Z.sigma_zero, onObjects, Category.assoc]

@[reassoc] theorem faceTwo :
    Y.δ (2 : Fin 3) ≫ onArrows Z u =
      u.app (op ⦋2⦌) ≫ Z.composablePairsIso.hom ≫ pullback.fst G.source G.target := by
  rw [onArrows, ← Category.assoc, SimplicialObject.δ_naturality,
    Category.assoc, Z.delta_two_two]

@[reassoc] theorem faceZero :
    Y.δ (0 : Fin 3) ≫ onArrows Z u =
      u.app (op ⦋2⦌) ≫ Z.composablePairsIso.hom ≫ pullback.snd G.source G.target := by
  rw [onArrows, ← Category.assoc, SimplicialObject.δ_naturality,
    Category.assoc, Z.delta_two_zero]

theorem faceOne :
    Y.δ (1 : Fin 3) ≫ onArrows Z u =
      u.app (op ⦋2⦌) ≫ Z.composablePairsIso.hom ≫ G.comp := by
  rw [onArrows, ← Category.assoc, SimplicialObject.δ_naturality,
    Category.assoc, Z.delta_two_one]

include hu in
/-- The pair of outer faces exhibits the scheme of composable arrows. -/
theorem pairSquare :
    IsPullback (Y.δ (2 : Fin 3)) (Y.δ (0 : Fin 3)) (Y.δ (0 : Fin 2)) (Y.δ (1 : Fin 2)) := by
  have h : IsPullback Z.composablePairsIso.hom (Z.simplicialScheme.δ (0 : Fin 3))
      (pullback.snd G.source G.target) Z.arrowsIso.hom :=
    IsPullback.of_horiz_isIso ⟨Z.delta_two_zero.symm⟩
  refine IsPullback.of_right ?_
    (SimplicialObject.δ_comp_δ Y (n := 0) (i := 0) (j := 1) (by decide)) (srcSquare Z u hu)
  rw [faceTwo, ← (tgtSquare Z u hu).w]
  exact (hu (SimplexCategory.δ (0 : Fin 3)).op).paste_horiz
    (h.paste_horiz (IsPullback.of_hasPullback G.source G.target))

/-- The middle face, viewed as an operation on composable arrows. -/
def composition :
    pullback (Y.δ (0 : Fin 2)) (Y.δ (1 : Fin 2)) ⟶ Y _⦋1⦌ :=
  (pairSquare Z u hu).isoPullback.inv ≫ Y.δ (1 : Fin 3)

theorem comp_src :
    composition Z u hu ≫ Y.δ (0 : Fin 2) =
      pullback.snd (Y.δ (0 : Fin 2)) (Y.δ (1 : Fin 2)) ≫ Y.δ (0 : Fin 2) := by
  have h : Y.δ (1 : Fin 3) ≫ Y.δ (0 : Fin 2) = Y.δ (0 : Fin 3) ≫ Y.δ (0 : Fin 2) :=
    SimplicialObject.δ_comp_δ Y (n := 0) (i := 0) (j := 0) (by decide)
  rw [composition, Category.assoc, h, ← Category.assoc, IsPullback.isoPullback_inv_snd]

theorem comp_tgt :
    composition Z u hu ≫ Y.δ (1 : Fin 2) =
      pullback.fst (Y.δ (0 : Fin 2)) (Y.δ (1 : Fin 2)) ≫ Y.δ (1 : Fin 2) := by
  have h : Y.δ (1 : Fin 3) ≫ Y.δ (1 : Fin 2) = Y.δ (2 : Fin 3) ≫ Y.δ (1 : Fin 2) :=
    (SimplicialObject.δ_comp_δ Y (n := 0) (i := 1) (j := 1) (by decide)).symm
  rw [composition, Category.assoc, h, ← Category.assoc, IsPullback.isoPullback_inv_fst]

theorem onComposition (T : Over S) (f g : T ⟶ Y _⦋1⦌)
    (w : f ≫ Y.δ (0 : Fin 2) = g ≫ Y.δ (1 : Fin 2)) :
    (pullback.lift f g w ≫ composition Z u hu) ≫ onArrows Z u =
      pullback.lift (f ≫ onArrows Z u) (g ≫ onArrows Z u)
        (composable (srcSquare Z u hu) (tgtSquare Z u hu).w w) ≫ G.comp := by
  rw [composition, Category.assoc, Category.assoc, faceOne,
    ← Category.assoc _ Z.composablePairsIso.hom, ← Category.assoc,
    ← Category.assoc]
  apply congrArg (· ≫ G.comp)
  apply pullback.hom_ext
  · simp only [Category.assoc, ← faceTwo, IsPullback.isoPullback_inv_fst_assoc,
      pullback.lift_fst_assoc, pullback.lift_fst]
  · simp only [Category.assoc, ← faceZero, IsPullback.isoPullback_inv_snd_assoc,
      pullback.lift_snd_assoc, pullback.lift_snd]

/-- The actual groupoid of the simplicial scheme, with its original
objects, arrows and faces. -/
def groupoid : GroupoidScheme S :=
  lift (srcSquare Z u hu) (tgtSquare Z u hu).w (onIdentity Z u)
    (Y.δ_comp_σ_self (i := (0 : Fin 1))) (Y.δ_comp_σ_succ (i := (0 : Fin 1)))
    (onComposition Z u hu) (comp_src Z u hu) (comp_tgt Z u hu)

/-- The original map of simplicial schemes in degrees zero and one. -/
def hom : GroupoidScheme.Hom (groupoid Z u hu) G :=
  projection (srcSquare Z u hu) (tgtSquare Z u hu).w (onIdentity Z u)
    (Y.δ_comp_σ_self (i := (0 : Fin 1))) (Y.δ_comp_σ_succ (i := (0 : Fin 1)))
    (onComposition Z u hu) (comp_src Z u hu) (comp_tgt Z u hu)

end StackMHS.Descent.Groupoid.Cartesian
