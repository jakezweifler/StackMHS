module

public import StackMHS.Weights.SpectralObjectCellExact
public import Mathlib.CategoryTheory.ComposableArrows.One
public import Mathlib.CategoryTheory.ComposableArrows.Two

/-!
# The cone intervals of a contravariant diagram of cells

The interval from i to j is the cone of T(j) ⟶ T(i). This orientation
is chosen so that the cohomology of intervals is covariant in both endpoints.
The interval long exact sequence and connecting homomorphisms are natural
in the interval and in the tower, before imposing any Hodge structure.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.ComposableArrows Opposite
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Cell

namespace StackMHS.Weights.CellTower

variable {C I : Type*} [Category* C] [Category* I]

section Naturality

variable {X Y Z X' Y' Z' : Cell C}
  {u : X ⟶ Y} {v : Y ⟶ Z} {u' : X' ⟶ Y'} {v' : Y' ⟶ Z'}
  (P : Cᵒᵖ ⥤ Cx)

/-- Naturality of the octahedral boundary for a pair of commuting squares. -/
theorem connecting_naturality (a : X' ⟶ X) (b : Y' ⟶ Y) (c : Z' ⟶ Z)
    (hu : a ≫ u = u' ≫ b) (hv : b ≫ v = v' ≫ c)
    {i j : ℤ} (h : i + 1 = j) (x : ((cone u).coh P).H i) :
    connecting u' v' P h ((pull P (coneMap u' u a b hu)).H i x) =
      (pull P (coneMap v' v b c hv)).H j (connecting u v P h x) := by
  have h₁ := DFunLike.congr_fun ((coneLES_naturality P u' u a b hu).comm_f i) x
  have h₂ := DFunLike.congr_fun ((coneLES_naturality P v' v b c hv).comm_δ h)
    ((pull P (inCone u)).H i x)
  simp only [connecting, AddMonoidHom.comp_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]

end Naturality

variable (T : I ⥤ (Cell C)ᵒᵖ)

/-- The contravariant transition map in the original category of cells. -/
abbrev transition {i j : I} (f : i ⟶ j) := (T.map f).unop

@[simp]
theorem transition_id (i : I) : transition T (𝟙 i) = 𝟙 _ := by
  simp [transition]

@[simp]
theorem transition_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    transition T (f ≫ g) = transition T g ≫ transition T f := by
  simp [transition]

theorem transition_square {D D' : ComposableArrows I 1} (φ : D ⟶ D') :
    transition T (app' φ 1) ≫ transition T (D.map' 0 1) =
      transition T (D'.map' 0 1) ≫ transition T (app' φ 0) := by
  rw [← transition_comp, ← transition_comp, naturality' φ 0 1]

/-- Interval functor of a cell diagram. -/
def interval : ComposableArrows I 1 ⥤ (Cell C)ᵒᵖ where
  obj D := op (cone (transition T (D.map' 0 1)))
  map {D D'} φ := (coneMap _ _ _ _ (transition_square T φ)).op
  map_id D := by
    apply Quiver.Hom.unop_inj
    simp only [Quiver.Hom.unop_op, app', NatTrans.id_app, transition_id, coneMap_id,
      unop_id]
  map_comp {D D' D''} φ ψ := by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Quiver.Hom.unop_op, app', NatTrans.comp_app, transition_comp,
      coneMap_comp]

variable (D : ComposableArrows I 2)

theorem triangle :
    transition T (D.map' 1 2) ≫ transition T (D.map' 0 1) = transition T (D.map' 0 2) := by
  rw [← transition_comp, ← D.map'_comp 0 1 2]

theorem interval_left :
    ((interval T).map ((mapFunctorArrows I 0 1 0 2 2).app D)).unop =
      leftArrow _ _ _ (triangle T D) := by
  change coneMap _ _ (transition T (D.map' 1 2)) (transition T (D.map' 0 0))
    (transition_square T ((mapFunctorArrows I 0 1 0 2 2).app D)) = _
  simp only [D.map'_self 0, transition_id, leftArrow]
  rfl

theorem interval_right :
    ((interval T).map ((mapFunctorArrows I 0 2 1 2 2).app D)).unop =
      rightArrow _ _ _ (triangle T D) := by
  change coneMap _ _ (transition T (D.map' 2 2)) (transition T (D.map' 0 1))
    (transition_square T ((mapFunctorArrows I 0 2 1 2 2).app D)) = _
  simp only [D.map'_self 2, transition_id, rightArrow]
  rfl

variable (P : Cᵒᵖ ⥤ Cx)

/-- The interval connecting map, with the sign of the original `coneδ`. -/
abbrev δ ⦃n m : ℤ⦄ (h : n + 1 = m) :=
  connecting (transition T (D.map' 1 2)) (transition T (D.map' 0 1)) P h

/-- The three exactness assertions for the interval cohomology. -/
theorem intervalLES :
    Cx.LES (pull P ((interval T).map ((mapFunctorArrows I 0 1 0 2 2).app D)).unop).H
      (pull P ((interval T).map ((mapFunctorArrows I 0 2 1 2 2).app D)).unop).H
      (δ T D P) := by
  rw [interval_left, interval_right]
  exact octahedral _ _ _ (triangle T D) P

/-- The connecting maps commute with every change of three cutoffs. -/
theorem δ_naturality {D D' : ComposableArrows I 2} (φ : D ⟶ D')
    {n m : ℤ} (h : n + 1 = m) (x : ((cone (transition T (D.map' 1 2))).coh P).H n) :
    δ T D' P h ((pull P ((interval T).map ((functorArrows I 1 2 2).map φ)).unop).H n x) =
      (pull P ((interval T).map ((functorArrows I 0 1 2).map φ)).unop).H m (δ T D P h x) :=
  connecting_naturality P (transition T (app' φ 2)) (transition T (app' φ 1))
    (transition T (app' φ 0)) (transition_square T ((functorArrows I 1 2 2).map φ))
    (transition_square T ((functorArrows I 0 1 2).map φ)) h x

section Maps

variable {T} {T' T'' : I ⥤ (Cell C)ᵒᵖ}

theorem map_square (α : T ⟶ T') {i j : I} (f : i ⟶ j) :
    (α.app j).unop ≫ transition T f = transition T' f ≫ (α.app i).unop :=
  congrArg Quiver.Hom.unop (α.naturality f)

/-- A map of cell diagrams gives a map of their cone intervals. -/
def intervalMap (α : T ⟶ T') : interval T ⟶ interval T' where
  app D := (coneMap _ _ _ _ (map_square α (D.map' 0 1))).op
  naturality D D' φ := by
    apply Quiver.Hom.unop_inj
    dsimp only [interval, unop_comp, Quiver.Hom.unop_op]
    simp only [coneMap_comp, map_square]

@[simp]
theorem intervalMap_id (T : I ⥤ (Cell C)ᵒᵖ) : intervalMap (𝟙 T) = 𝟙 (interval T) := by
  ext D
  simp only [intervalMap, NatTrans.id_app, unop_id, coneMap_id, op_id]
  rfl

@[simp]
theorem intervalMap_comp (α : T ⟶ T') (β : T' ⟶ T'') :
    intervalMap (α ≫ β) = intervalMap α ≫ intervalMap β := by
  apply NatTrans.ext
  funext D
  apply Quiver.Hom.unop_inj
  dsimp only [intervalMap, NatTrans.comp_app, interval, unop_comp, Quiver.Hom.unop_op]
  rw [coneMap_comp]

/-- Naturality of the connecting maps for every map of cell diagrams. -/
theorem δ_map (α : T ⟶ T') {n m : ℤ} (h : n + 1 = m)
    (x : ((cone (transition T (D.map' 1 2))).coh P).H n) :
    δ T' D P h ((pull P ((intervalMap α).app ((functorArrows I 1 2 2).obj D)).unop).H n x) =
      (pull P ((intervalMap α).app ((functorArrows I 0 1 2).obj D)).unop).H m (δ T D P h x) :=
  connecting_naturality P _ _ _ (map_square α (D.map' 1 2)) (map_square α (D.map' 0 1)) h x

end Maps

end StackMHS.Weights.CellTower
