module

public import StackMHS.Geometry.CechPresentation

/-!
# The nerve of a representable presentation

The constant strings of identity arrows give a natural simplicial map
from the object scheme into any scheme groupoid nerve. If the source is
an isomorphism, the Segal pullbacks make this map invertible in all
degrees. In particular this computes the nerve of the identity Čech
groupoid without replacing the Stacks presentation by a different one.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.Groupoids
open scoped Simplicial

namespace StackMHS

namespace Descent.Groupoid

variable {S : Scheme.{0}} (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

def collapse (n : SimplexCategory) : n ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0

/-- Identity strings in every simplicial degree. -/
def constantStrings : (SimplicialObject.const _).obj (objects G) ⟶ nerve G where
  app j := (objectsIso G).inv ≫ (nerve G).map (collapse j.unop).op
  naturality i j f := by
    change 𝟙 (objects G) ≫ _ = _
    rw [Category.id_comp, Category.assoc, ← Functor.map_comp]
    congr 2

variable {G} {H : GroupoidScheme S} [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

theorem constantStrings_natural (f : GroupoidScheme.Hom G H) :
    constantStrings G ≫ nerveMap f =
      (SimplicialObject.const _).map (mapOver f.mapObjects) ≫ constantStrings H := by
  have h : (objectsIso G).inv ≫ (nerveMap f).app (op ⦋0⦌) =
      mapOver f.mapObjects ≫ (objectsIso H).inv := by
    apply (cancel_mono (objectsIso H).hom).mp
    rw [Category.assoc, Category.assoc, nerveMap_objects, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  ext1 j
  change ((objectsIso G).inv ≫ (nerve G).map (collapse j.unop).op) ≫ _ =
    mapOver f.mapObjects ≫ (objectsIso H).inv ≫ _
  rw [Category.assoc, (nerveMap f).naturality, ← Category.assoc, h, Category.assoc]

variable (G) [IsIso (source G)]

theorem isIso_last : IsIso ((nerve G).map Segal.last.op) := by
  have he : Segal.last = SimplexCategory.δ (0 : Fin 2) := by ext i; fin_cases i; rfl
  rw [he]
  have ht : IsIso ((nerve G).δ (0 : Fin 2) ≫ (objectsIso G).hom) := by
    rw [delta_source]
    infer_instance
  exact IsIso.of_isIso_comp_right ((nerve G).δ (0 : Fin 2)) (objectsIso G).hom

theorem isIso_collapse (n : ℕ) : IsIso ((nerve G).map (collapse ⦋n⦌).op) := by
  induction n with
  | zero =>
    rw [show collapse ⦋0⦌ = 𝟙 _ from Subsingleton.elim _ _, op_id, CategoryTheory.Functor.map_id]
    infer_instance
  | succ n ih =>
    have hs := (segal G n).isIso_snd_of_isIso (isIso_last G)
    have hc : (nerve G).map (collapse ⦋n+1⦌).op ≫ (nerve G).map (Segal.tail n).op =
        (nerve G).map (collapse ⦋n⦌).op := by
      rw [← Functor.map_comp, ← op_comp]
      congr 2
    have : IsIso ((nerve G).map (collapse ⦋n+1⦌).op ≫ (nerve G).map (Segal.tail n).op) := by
      rw [hc]
      exact ih
    exact IsIso.of_isIso_comp_right _ ((nerve G).map (Segal.tail n).op)

instance constantStrings_isIso : IsIso (constantStrings G) := by
  have h (j : SimplexCategoryᵒᵖ) : IsIso ((constantStrings G).app j) := by
    obtain ⟨⟨n⟩⟩ := j
    have := isIso_collapse G n
    exact (inferInstance : IsIso ((objectsIso G).inv ≫ (nerve G).map (collapse ⦋n⦌).op))
  exact NatIso.isIso_of_isIso_app _

end Descent.Groupoid

namespace Presentation

open Descent.Groupoid

variable {S : Scheme.{0}} (X : SFT S)

instance source_scheme : IsIso (source (scheme X).groupoid) := by
  let d := 𝟙 (Over.mk X.π)
  let a := asIso (pullback.snd d d)
  have : IsSFT (Over.mk X.π).hom := X.sft
  have : IsSFT (pullback d d).hom := isSFT_pullback (IsPullback.of_hasPullback d d)
  exact (isoOver a).isIso_hom

/-- The actual Stacks simplicial scheme of the identity Čech groupoid is constant. -/
def schemeNerveIso :
    (SimplicialObject.const _).obj X ≅ Descent.Groupoid.nerve (scheme X).groupoid :=
  @asIso _ _ _ _ (constantStrings (scheme X).groupoid) (constantStrings_isIso _)

theorem schemeNerveIso_natural {X Y : SFT S} (f : X ⟶ Y) :
    (schemeNerveIso X).hom ≫ nerveMap (hom (schemeMap f)) =
      (SimplicialObject.const _).map f ≫ (schemeNerveIso Y).hom :=
  constantStrings_natural (hom (schemeMap f))

end Presentation
end StackMHS
