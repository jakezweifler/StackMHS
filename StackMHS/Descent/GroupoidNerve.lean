module

public import StackMHS.Descent.GroupoidOver
public import StackMHS.Descent.GroupoidSegal
public import StacksFrontier.AlgebraicGeometry.Simplicial.GroupoidNerve

/-!
# The Stacks groupoid nerve as a simplicial diagram in SFT

The pinned Stacks implementation of the nerve of a groupoid scheme
([Stacks Project, Tag 07TN](https://stacks.math.columbia.edu/tag/07TN))
takes values in schemes over S. Its public functor-of-points description
gives the Segal pullbacks used here to show that *all* levels lie in SFT,
assuming this only for the object and arrow schemes.

We use the Stacks convention that the zeroth face is source and the first
face is target. This corresponds to composable strings in the opposite
of the groupoid of generalized points.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open Stacks.Groupoids Stacks.Groupoids.GroupoidScheme
open scoped Simplicial

universe u
namespace StackMHS.Descent.Groupoid

variable {S : Scheme.{u}} {G : GroupoidScheme S}

/-- Every Stacks nerve has the first-edge Segal pullback, without
finiteness conditions. -/
theorem segalOver (X : G.GroupoidSimplicialScheme) (n : ℕ) :
    IsPullback (X.simplicialScheme.map (Segal.edge n).op)
      (X.simplicialScheme.map (Segal.tail n).op)
      (X.simplicialScheme.map Segal.last.op)
      (X.simplicialScheme.map (Segal.start n).op) :=
  Segal.isPullback X.simplicialScheme (fun T => (G.Evaluation T)ᵒᵖ)
    X.pointEquiv X.pointEquiv_map n

variable [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- Separatedness and finite type propagate from the object and arrow
schemes to every degree of the nerve. -/
theorem levelSFT (X : G.GroupoidSimplicialScheme) (n : ℕ) :
    IsSFT (X.simplicialScheme _⦋n⦌).hom := by
  let h₀ := isSFT_iso X.objectsIso
  let h₁ := isSFT_iso X.arrowsIso
  induction n with
  | zero => exact h₀
  | succ n ih => exact isSFT_pullback (segalOver X n)

/-- Any realization of the Stacks nerve as a simplicial scheme in SFT. -/
abbrev nerveOf (X : G.GroupoidSimplicialScheme) : SimplicialObject (SFT S) :=
  diagram X.simplicialScheme (fun i => levelSFT X i.unop.len)

theorem segalOf (X : G.GroupoidSimplicialScheme) (n : ℕ) :
    IsPullback ((nerveOf X).map (Segal.edge n).op) ((nerveOf X).map (Segal.tail n).op)
      ((nerveOf X).map Segal.last.op) ((nerveOf X).map (Segal.start n).op) :=
  SFT.isPullback_of_hom ((segalOver X n).map (Over.forget S))

variable (G : GroupoidScheme S) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

/-- The actual Stacks nerve restricted to SFT. -/
abbrev nerve : SimplicialObject (SFT S) := nerveOf (groupoidSimplicialScheme G)

/-- The object scheme of the groupoid. -/
abbrev objects : SFT S := ofOver G.objects

/-- The arrow scheme of the groupoid. -/
abbrev arrows : SFT S := ofOver G.arrows

/-- The source map. -/
def source : arrows G ⟶ objects G := mapOver G.source

/-- The target map. -/
def target : arrows G ⟶ objects G := mapOver G.target

/-- Insert an identity arrow. -/
def identity : objects G ⟶ arrows G := mapOver G.identity

/-- Canonical identification in degree zero. -/
def objectsIso : (nerve G) _⦋0⦌ ≅ objects G :=
  let := levelSFT (groupoidSimplicialScheme G) 0
  isoOver (groupoidSimplicialScheme G).objectsIso

/-- Canonical identification in degree one. -/
def arrowsIso : (nerve G) _⦋1⦌ ≅ arrows G :=
  let := levelSFT (groupoidSimplicialScheme G) 1
  isoOver (groupoidSimplicialScheme G).arrowsIso

@[reassoc] theorem delta_source :
    (nerve G).δ (0 : Fin 2) ≫ (objectsIso G).hom = (arrowsIso G).hom ≫ source G :=
  SFT.Hom.ext (congrArg (fun f => f.left) (groupoidSimplicialScheme G).delta_one_zero)

@[reassoc] theorem delta_target :
    (nerve G).δ (1 : Fin 2) ≫ (objectsIso G).hom = (arrowsIso G).hom ≫ target G :=
  SFT.Hom.ext (congrArg (fun f => f.left) (groupoidSimplicialScheme G).delta_one_one)

@[reassoc] theorem sigma_identity :
    (nerve G).σ (0 : Fin 1) ≫ (arrowsIso G).hom = (objectsIso G).hom ≫ identity G :=
  SFT.Hom.ext (congrArg (fun f => f.left) (groupoidSimplicialScheme G).sigma_zero)

theorem segal (n : ℕ) :
    IsPullback ((nerve G).map (Segal.edge n).op) ((nerve G).map (Segal.tail n).op)
      ((nerve G).map Segal.last.op) ((nerve G).map (Segal.start n).op) :=
  segalOf (groupoidSimplicialScheme G) n

end StackMHS.Descent.Groupoid
