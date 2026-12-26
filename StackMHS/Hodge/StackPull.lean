module

public import StackMHS.Hodge.StackWeights

/-!
# Computing pullbacks in chosen presentations

Let f be a map of algebraic stacks and let a homomorphism a between
two presentations compute its image in the localized category. For
example, this condition can be checked on any representing span.
Then the actual stack pullback is computed by a. When the source
presentation has proper étale source, restriction to the object scheme
characterizes the pullback. With a Cartesian source square, even the
normalized transfer splitting commutes with pullback.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.Groupoids
open StackMHS.Betti StackMHS.Descent.Groupoid StackMHS.GroupoidBetti

universe w

namespace StackMHS.SFTStack

variable {K : Type} [Field K] {B : BigFppfSite.{0}} {hS : B.Contains (Sp K)}
    (s : K →+* ℂ) {X Y : SFTStack.{w} B (Sp K) hS}
    {G J : GroupoidScheme (Sp K)}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom] [IsSFT J.objects.hom] [IsSFT J.arrows.hom]
    (u : (Presentation.project _).obj (Presentation.of G) ≅ toPresentation.obj X)
    (v : (Presentation.project _).obj (Presentation.of J) ≅ toPresentation.obj Y)
    (a : GroupoidScheme.Hom G J) (f : X ⟶ Y)
    (h : u.hom ≫ toPresentation.map f =
      (Presentation.project _).map (show Presentation.of G ⟶ Presentation.of J from a) ≫ v.hom)

include h

@[reassoc] theorem compute_natural (i : ℤ) :
    (ordinary s i).map f.op ≫ (compute s X u i).hom =
      (compute s Y v i).hom ≫ GroupoidBetti.pull s i a := by
  have e := congrArg (fun g => (Presentation.localized s i).map (Quiver.Hom.op g)) h
  dsimp only at e
  rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp] at e
  exact e.trans (congrArg ((compute s Y v i).hom ≫ ·)
    (Presentation.localized_map s i (show Presentation.of G ⟶ Presentation.of J from a)))

variable (n : ℕ)

@[reassoc] theorem restrict_natural :
    (ordinary s n).map f.op ≫ restrict s X u n =
      restrict s Y v n ≫ (schemeCohomology s n).map (mapOver a.mapObjects).op := by
  rw [restrict, restrict, ← Category.assoc, compute_natural s u v a f h, Category.assoc,
    objectRestriction_natural, Category.assoc]

variable [IsProper (source G).hom] [Etale (source G).hom]

/-- A formula for the pullback involving only the map on objects
and the normalized transfer on the presentation of the source. -/
theorem pull_formula :
    (ordinary s n).map f.op =
      restrict s Y v n ≫ (schemeCohomology s n).map (mapOver a.mapObjects).op ≫
        retract s X u n := by
  rw [← Category.assoc, ← restrict_natural s u v a f h, Category.assoc, restrict_retract,
    Category.comp_id]

/-- Test two candidate formulas on the atlas alone. -/
theorem pull_eq_iff (k : H s n Y ⟶ H s n X) :
    (ordinary s n).map f.op = k ↔
      restrict s Y v n ≫ (schemeCohomology s n).map (mapOver a.mapObjects).op =
        k ≫ restrict s X u n := by
  rw [← restrict_natural s u v a f h]
  have : IsSplitMono (restrict s X u n) := ⟨⟨splitting s X u n⟩⟩
  exact (cancel_mono (restrict s X u n)).symm

variable [IsProper (source J).hom] [Etale (source J).hom]

@[reassoc] theorem retract_natural
    (ha : IsPullback (mapOver a.mapArrows) (source G) (source J) (mapOver a.mapObjects)) :
    (schemeCohomology s n).map (mapOver a.mapObjects).op ≫ retract s X u n =
      retract s Y v n ≫ (ordinary s n).map f.op := by
  apply (cancel_mono (compute s X u n).hom).mp
  rw [retract, retract, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Category.assoc, compute_natural s u v a f h, Category.assoc, Iso.inv_hom_id_assoc,
    objectRetraction_natural s n a ha]

end StackMHS.SFTStack
