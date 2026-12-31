import StackMHS.Descent.GroupoidMap

/-! Run via `lake env lean tests/Groupoid.lean`. -/

open CategoryTheory AlgebraicGeometry
open Stacks.Groupoids
open StackMHS.Descent.Groupoid
open scoped Simplicial

#check @isSFT_pullback
#check @Segal.isPullback
#check @segalOver
#check @levelSFT
#check @StackMHS.Descent.Groupoid.nerve
#check @objectsIso
#check @arrowsIso
#check @delta_source
#check @delta_target
#check @segal
#print axioms isSFT_pullback
#print axioms diagramMap
#print axioms mapOver_pullback
#print axioms Segal.isPullback
#print axioms segalOver
#print axioms levelSFT
#print axioms nerveOf
#print axioms StackMHS.Descent.Groupoid.nerve
#print axioms segal
#print axioms objectsIso
#print axioms arrowsIso
#print axioms delta_source
#print axioms delta_target
#print axioms sigma_identity

noncomputable section Examples

variable {K : Type} [Field K] (G : GroupoidScheme (Sp K))
  [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- The imported nerve produces an ordinary finite-type simplicial scheme
over a field, in every degree. -/
example : SimplicialObject (SchFT K) := StackMHS.Descent.Groupoid.nerve G

example (n : ℕ) :
    IsSFT ((GroupoidScheme.groupoidSimplicialScheme G).simplicialScheme _⦋n⦌).hom :=
  levelSFT _ n

/-- The map from the fourth level to the third is the pullback of the
terminal-vertex map from the arrow scheme in the nerve coordinates. -/
example :
    let X := StackMHS.Descent.Groupoid.nerve G
    IsPullback (X.map (Segal.edge 3).op) (X.map (Segal.tail 3).op)
      (X.map Segal.last.op) (X.map (Segal.start 3).op) :=
  segal G 3

end Examples

#check @StackMHS.Descent.Groupoid.nerveMap
#check @nerveMap_comp
#print axioms StackMHS.Descent.Groupoid.evaluation
#print axioms mapPoint_natural
#print axioms mapDiagram
#print axioms StackMHS.Descent.Groupoid.nerveMap
#print axioms nerveMap_objects
#print axioms nerveMap_arrows
#print axioms StackMHS.Descent.Groupoid.map_ext
#print axioms nerveMap_id
#print axioms nerveMap_comp

section Maps

variable {S : Scheme.{0}} {G H : GroupoidScheme S}
    [IsSFT G.objects.hom] [IsSFT G.arrows.hom]
    [IsSFT H.objects.hom] [IsSFT H.arrows.hom]

/-- Equality of the two structural maps forces equality of the entire
simplicial pullback. -/
example (f g : GroupoidScheme.Hom G H)
    (h : f.mapObjects = g.mapObjects) (k : f.mapArrows = g.mapArrows) :
    nerveMap f = nerveMap g := by
  apply StackMHS.Descent.Groupoid.map_ext
  · rw [← cancel_mono (objectsIso H).hom, nerveMap_objects, nerveMap_objects, h]
  · rw [← cancel_mono (arrowsIso H).hom, nerveMap_arrows, nerveMap_arrows, k]

end Maps
