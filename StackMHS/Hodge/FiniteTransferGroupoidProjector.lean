module

public import StackMHS.Hodge.FiniteTransferProjector
public import StackMHS.Weights.FiniteTransferGroupoid

/-!
# The Reynolds operator of a finite étale groupoid

Averaging target pullback over the source fibers gives an idempotent
on the object cohomology in MHSCat. The projection and inclusion are
the canonical transfer to the nerve and restriction to the objects.
The projection is natural for groupoid homomorphisms whose square on
the source maps is cartesian.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Groupoids StackMHS.Betti StackMHS.Descent.Groupoid
open StackMHS.Weights.SimplicialTower StackMHS.Weights.FiniteTransfer
open scoped Simplicial StackMHS.Betti

namespace StackMHS.GroupoidBetti

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom] (n : ℕ)

abbrev compareVertices :
    (schemeCohomology s n).obj (op (objects G)) ≅
      MHSCat.of (schemeMHS s n (Descent.Groupoid.nerve G _⦋0⦌)) :=
  (schemeCohomology s n).mapIso (objectsIso G).op

abbrev compareEdges :
    (schemeCohomology s n).obj (op (arrows G)) ≅
      MHSCat.of (schemeMHS s n (Descent.Groupoid.nerve G _⦋1⦌)) :=
  (schemeCohomology s n).mapIso (arrowsIso G).op

theorem compareVertices_target :
    (compareVertices s G n).hom ≫ facePull s (Descent.Groupoid.nerve G) n 1 =
      (schemeCohomology s n).map (target G).op ≫ (compareEdges s G n).hom :=
  (singularPull_comp s n _ _).symm.trans
    ((congrArg (singularPull s n) (delta_target G)).trans (singularPull_comp s n _ _))

variable [IsProper (source G).hom] [Etale (source G).hom]

abbrev sourceTransfer :
    (schemeCohomology s n).obj (op (arrows G)) ⟶ (schemeCohomology s n).obj (op (objects G)) :=
  FiniteTransfer.morphism s (source G) n

theorem compareEdges_sourceTransfer :
    (compareEdges s G n).hom ≫ firstTransfer s n (cartesian_nerve G) 0 =
      sourceTransfer s G n ≫ (compareVertices s G n).hom := by
  have := (cartesian_nerve G).proper 0
  have := (cartesian_nerve G).etale 0
  have h : IsPullback (arrowsIso G).hom ((Descent.Groupoid.nerve G).δ (0 : Fin 2))
      (source G) (objectsIso G).hom := IsPullback.of_horiz_isIso ⟨(delta_source G).symm⟩
  exact FiniteTransfer.morphism_baseChange s _ n h

/-- Average target pullback over all arrows with a fixed source. -/
abbrev reynolds := (schemeCohomology s n).map (target G).op ≫ sourceTransfer s G n

theorem compareVertices_reynolds :
    (compareVertices s G n).hom ≫ projector s n (cartesian_nerve G) =
      reynolds s G n ≫ (compareVertices s G n).hom := by
  unfold projector reynolds
  rw [← Category.assoc, compareVertices_target, Category.assoc, compareEdges_sourceTransfer,
    Category.assoc]

/-- A retraction of the restriction map in mixed Hodge structures. -/
abbrev objectRetraction : (schemeCohomology s n).obj (op (objects G)) ⟶ cohomology s n G :=
  (compareVertices s G n).hom ≫ vertexRetraction s n (cartesian_nerve G)

@[reassoc (attr := simp)]
theorem objectRestriction_retraction :
    objectRestriction s G n ≫ objectRetraction s G n = 𝟙 _ := by
  change (vertexRestriction s (Descent.Groupoid.nerve G) n ≫ (compareVertices s G n).inv) ≫
    (compareVertices s G n).hom ≫ vertexRetraction s n (cartesian_nerve G) = _
  rw [Category.assoc, Iso.inv_hom_id_assoc, restrict_vertexRetraction]
  rfl

@[reassoc]
theorem objectRetraction_restriction :
    objectRetraction s G n ≫ objectRestriction s G n = reynolds s G n := by
  change ((compareVertices s G n).hom ≫ vertexRetraction s n (cartesian_nerve G)) ≫
    vertexRestriction s (Descent.Groupoid.nerve G) n ≫ (compareVertices s G n).inv = _
  rw [Category.assoc, ← Category.assoc (vertexRetraction ..), vertexRetraction_restrict,
    ← Category.assoc, compareVertices_reynolds, Category.assoc, Iso.hom_inv_id, Category.comp_id]

@[reassoc (attr := simp)]
theorem reynolds_idempotent : reynolds s G n ≫ reynolds s G n = reynolds s G n := by
  rw [← objectRetraction_restriction, Category.assoc, objectRestriction_retraction_assoc]

/-- This splitting works before taking any weight or Hodge filtration. -/
def objectSplitting : SplitMono (objectRestriction s G n) :=
  ⟨objectRetraction s G n, objectRestriction_retraction s G n⟩

section Naturality

variable {G} {H : GroupoidScheme (Sp K)} [IsSFT H.objects.hom] [IsSFT H.arrows.hom]
    [IsProper (source H).hom] [Etale (source H).hom] (f : GroupoidScheme.Hom G H)
    (hf : IsPullback (mapOver f.mapArrows) (source G) (source H) (mapOver f.mapObjects))

include hf

@[reassoc]
theorem reynolds_natural :
    (schemeCohomology s n).map (mapOver f.mapObjects).op ≫ reynolds s G n =
      reynolds s H n ≫ (schemeCohomology s n).map (mapOver f.mapObjects).op := by
  have h : mapOver f.mapArrows ≫ target H = target G ≫ mapOver f.mapObjects :=
    SFT.Hom.ext (congrArg (fun a => a.left) f.map_target)
  have h₁ : (schemeCohomology s n).map (mapOver f.mapObjects).op ≫
      (schemeCohomology s n).map (target G).op =
        (schemeCohomology s n).map (target H).op ≫ (schemeCohomology s n).map (mapOver f.mapArrows).op :=
    (singularPull_comp s n _ _).symm.trans
      ((congrArg (singularPull s n) h.symm).trans (singularPull_comp s n _ _))
  have h₂ : (schemeCohomology s n).map (mapOver f.mapArrows).op ≫ sourceTransfer s G n =
      sourceTransfer s H n ≫ (schemeCohomology s n).map (mapOver f.mapObjects).op :=
    FiniteTransfer.morphism_baseChange s _ n hf
  unfold reynolds
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

@[reassoc]
theorem objectRetraction_natural :
    (schemeCohomology s n).map (mapOver f.mapObjects).op ≫ objectRetraction s G n =
      objectRetraction s H n ≫ pull s n f := by
  have := finiteEtale_mono s G n
  rw [← cancel_mono (objectRestriction s G n), Category.assoc, objectRetraction_restriction,
    Category.assoc, objectRestriction_natural, objectRetraction_restriction_assoc,
    reynolds_natural s n f hf]
  exact Category.assoc ..

end Naturality

end StackMHS.GroupoidBetti
