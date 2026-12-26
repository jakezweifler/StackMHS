module

public import StackMHS.Betti.Point.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# Diagrams over a scheme with separated finite-type terms

The groupoid nerve in Stacks takes values in the slice of schemes.
This file restricts any such diagram with separated finite-type terms
to the full subcategory used by Betti theory. The restriction respects
arrows, isomorphisms and pullback squares.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry

universe u v w

namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{u}} {X Y Z W : Over S}

/-- The object of SFT carried by a suitable scheme over S. -/
abbrev ofOver (X : Over S) [IsSFT X.hom] : SFT S := ⟨X.left, X.hom⟩

/-- Every morphism of such schemes is separated and of finite type. -/
theorem isSFT_left [IsSFT X.hom] [IsSFT Y.hom] (f : X ⟶ Y) : IsSFT f.left := by
  let : IsSFT (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  exact IsSFT.of_comp f.left Y.hom

theorem isSFT_iso (e : X ≅ Y) [IsSFT Y.hom] : IsSFT X.hom := by
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget S).map e.hom))
  let : IsSFT e.hom.left := {}
  rw [← Over.w e.hom]
  infer_instance

/-- A pullback over a separated finite-type scheme stays in SFT. -/
theorem isSFT_pullback [IsSFT X.hom] [IsSFT Y.hom] [IsSFT Z.hom]
    {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) :
    IsSFT W.hom := by
  let : IsSFT b.left := MorphismProperty.of_isPullback (P := @IsSFT)
    (h.map (Over.forget S)) (isSFT_left f)
  rw [← Over.w b]
  infer_instance

section Maps

variable [IsSFT X.hom] [IsSFT Y.hom] [IsSFT Z.hom] [IsSFT W.hom]

/-- Restrict arrows in the slice to the Betti category. -/
def mapOver (f : X ⟶ Y) : ofOver X ⟶ ofOver Y := ⟨f.left, Over.w f⟩

@[simp] theorem mapOver_hom (f : X ⟶ Y) : (mapOver f).hom = f.left := rfl

@[simp] theorem mapOver_id (X : Over S) [IsSFT X.hom] : mapOver (𝟙 X) = 𝟙 _ := rfl

@[simp] theorem mapOver_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapOver (f ≫ g) = mapOver f ≫ mapOver g := rfl

/-- Restrict a slice isomorphism. -/
def isoOver (e : X ≅ Y) : ofOver X ≅ ofOver Y where
  hom := mapOver e.hom
  inv := mapOver e.inv
  hom_inv_id := by rw [← mapOver_comp, e.hom_inv_id, mapOver_id]
  inv_hom_id := by rw [← mapOver_comp, e.inv_hom_id, mapOver_id]

theorem mapOver_pullback {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) : IsPullback (mapOver a) (mapOver b) (mapOver f) (mapOver g) :=
  SFT.isPullback_of_hom (h.map (Over.forget S))

end Maps

section Diagram

variable {I : Type v} [Category.{w} I] (X Y : I ⥤ Over S)
    (hx : ∀ i, IsSFT (X.obj i).hom) (hy : ∀ i, IsSFT (Y.obj i).hom)

/-- Restrict a slice diagram with separated finite-type levels to SFT. -/
def diagram : I ⥤ SFT S where
  obj i := @ofOver S (X.obj i) (hx i)
  map {i j} f := @mapOver S (X.obj i) (X.obj j) (hx i) (hx j) (X.map f)
  map_id i := by simp
  map_comp f g := by simp

/-- Restrict a morphism of slice diagrams. -/
def diagramMap (f : X ⟶ Y) : diagram X hx ⟶ diagram Y hy where
  app i := @mapOver S (X.obj i) (Y.obj i) (hx i) (hy i) (f.app i)
  naturality i j g := by
    apply SFT.Hom.ext
    exact congrArg (fun a => a.left) (f.naturality g)

end Diagram

end StackMHS.Descent.Groupoid
