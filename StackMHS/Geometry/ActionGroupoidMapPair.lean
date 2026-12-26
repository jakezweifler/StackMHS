module

public import StackMHS.Geometry.ActionGroupoidMap
public import StackMHS.Geometry.PresentationPair
public import StackMHS.Geometry.EquivariantCompactification

/-!
# Pairs of actual finite action groupoids

An equivariant compactification gives a morphism of SFT presentations
from the boundary action to the ambient one. A proper equivariant map
with a chosen extension gives a strictly commutative square of these
groupoid homomorphisms.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Stacks.Groupoids

namespace StackMHS.FiniteAction

variable {S : Scheme.{0}} {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
  {D X : SFT S} (x : G →* End D) (a : G →* End X) (u : D ⟶ X)
  (hu : ∀ g, (x g).asHom ≫ u = u ≫ (a g).asHom)

/-- The arrow of presentations associated to a G-equivariant map. -/
abbrev actionPair (hu : ∀ g, (x g).asHom ≫ u = u ≫ (a g).asHom) :
    Presentation.Pair S :=
  Arrow.mk (presentationMap x a (MonoidHom.id G) u hu)

/-- The comparison of simplicial pairs from normalized coordinates to
the actual Stacks groupoid nerves. -/
def pairNerveIso :
    Arrow.mk (ActionNerve.map x a (MonoidHom.id G) u hu) ≅
      (Presentation.Pair.nerves S).obj (actionPair x a u hu) :=
  Arrow.isoMk' _ _ (nerveIso x) (nerveIso a)
    (nerveIso_natural x a (MonoidHom.id G) u hu).symm

end StackMHS.FiniteAction

namespace StackMHS.Compactification.Action

open FiniteAction

variable {S : Scheme.{0}} {G H : Type} [Group G] [Finite G] [Group H] [Finite H]
    {U V : SFT S} {A : Compactification U} {B : Compactification V}
    {a : G →* End U} {b : H →* End V} (r : Action A a) (t : Action B b)

/-- The compactifying pair of Stacks groupoids. -/
abbrev presentationPair : Presentation.Pair S :=
  actionPair r.boundary r.ambient A.inclusion r.boundary_comm

variable (φ : G →* H) {f : U ⟶ V} [IsProper f.hom] (l : Extension A B f)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom)

/-- Proper maps with a specified extension act on the compactifying
groupoid pairs. -/
def presentationPairMap (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    r.presentationPair ⟶ t.presentationPair :=
  Arrow.homMk'
    (presentationMap r.boundary t.boundary φ l.boundaryMap (r.boundaryMap_comm t φ l e))
    (presentationMap r.ambient t.ambient φ l.map (r.ambient_comm t φ l e))
    (hom_square r.ambient t.ambient φ l.map (r.ambient_comm t φ l e)
      A.inclusion B.inclusion l.boundaryMap l.boundary_comm r.boundary t.boundary
      r.boundary_comm t.boundary_comm (r.boundaryMap_comm t φ l e))

end StackMHS.Compactification.Action
