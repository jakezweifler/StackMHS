module

public import StackMHS.Geometry.Localization
public import StackMHS.Geometry.ClosedUnionMap

/-!
# Maps of the triples for localization

A proper morphism of the ambients, extended to compactifications, and
a compatible proper map on the closed parts give a map of triples.
In particular, changing the compactification also gives such a map.
There is no requirement that the induced square on the closed complements
be a scheme-theoretic fiber product.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace StackMHS.Compactification.Localization

variable {S : Scheme.{0}} {Z T X Y : SFT S} {A : Compactification X} {B : Compactification Y}
    {f : X ⟶ Y} [IsProper f.hom] (l : Extension A B f)
    {z : Z ⟶ X} {t : T ⟶ Y} [IsClosedImmersion z.hom] [IsClosedImmersion t.hom]
    (g : Z ⟶ T) (w : z ≫ f = g ≫ t)

include w in
omit [IsProper f.hom] [IsClosedImmersion z.hom] [IsClosedImmersion t.hom] in
theorem over_closed : (z ≫ A.j) ≫ l.map = g ≫ t ≫ B.j := by
  rw [Category.assoc, l.comm, ← Category.assoc, w, Category.assoc]

/-- The map on scheme-theoretic closures of closed parts. -/
def closedExtension : Extension (closedModel A z) (closedModel B t) g :=
  closeExtension g l.map (over_closed l g w)

omit [IsProper f.hom] in
@[reassoc] theorem closedExtension_map : (closedExtension l g w).map ≫ (extension B t).map =
    (extension A z).map ≫ l.map := closeMap_embed g l.map (over_closed l g w)

/-- The map on enlarged boundaries. -/
def unionMap : union A z ⟶ union B t :=
  Geometry.ClosedUnion.map l.boundaryMap (closedExtension l g w).map l.map
    l.boundary_comm.symm (closedExtension_map l g w).symm

@[reassoc] theorem inner_unionMap :
    inner A z ≫ unionMap l g w = l.boundaryMap ≫ inner B t :=
  Geometry.ClosedUnion.left_map _ _ _ _ _

@[reassoc] theorem side_unionMap :
    side A z ≫ unionMap l g w = (closedExtension l g w).map ≫ side B t :=
  Geometry.ClosedUnion.right_map _ _ _ _ _

@[reassoc] theorem unionMap_outer :
    unionMap l g w ≫ outer B t = outer A z ≫ l.map :=
  Geometry.ClosedUnion.map_inclusion _ _ _ _ _

/-- The map of the two pairs making up the connecting homomorphism. -/
def innerMap : Arrow.mk (inner A z) ⟶ Arrow.mk (inner B t) :=
  Arrow.homMk l.boundaryMap (unionMap l g w) (inner_unionMap l g w).symm

def outerMap : Arrow.mk (outer A z) ⟶ Arrow.mk (outer B t) :=
  Arrow.homMk (unionMap l g w) l.map (unionMap_outer l g w)

theorem excision_natural [IsProper g.hom] :
    excisionMap A z ≫ innerMap l g w = (closedExtension l g w).pair ≫ excisionMap B t := by
  ext1
  · change (extension A z).boundaryMap ≫ l.boundaryMap =
      (closedExtension l g w).boundaryMap ≫ (extension B t).boundaryMap
    apply SFT.Hom.ext
    apply (cancel_mono B.inclusion.hom).mp
    rw [← SFT.comp_hom, ← SFT.comp_hom, Category.assoc, Category.assoc,
      Extension.boundary_comm, Extension.boundary_comm, Extension.boundary_comm_assoc,
      Extension.boundary_comm_assoc, closedExtension_map]
  · exact side_unionMap l g w

end StackMHS.Compactification.Localization
