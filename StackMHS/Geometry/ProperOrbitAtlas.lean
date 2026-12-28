module

public import StackMHS.Geometry.ProperOrbitQuotient
public import StackMHS.Boundary.AtlasInteriorStack

/-!
# Proper analytic presentations with normal crossings boundary

Apply the geometric criteria to the given groupoid of a normal
crossings atlas, with hypotheses on the actual compactifying stack.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS.Descent StackMHS.Descent.Groupoid

universe w

namespace StackMHS.Boundary.NCAtlas

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))

/-- Properness of the compactifying stack gives the two global
geometric conditions for the analytic duality argument. -/
theorem properOrbit
    (hp : AlgebraicStacks.IsProper B (Sp ℂ) hS
      (structureMorphism B (Sp ℂ) hS (A.ambientStack.{w} hS).algebraicStack)) :
    AlgebraicGeometry.IsProper (endpoints A.groupoid).hom ∧
      CompactSpace (Orbit A.groupoid (Sp.pt (RingHom.id ℂ))) :=
  StackQuotient.properOrbit.{w} (A := A.groupoid) (h := hS)
    (A.ambient_contains_objects hS) (A.ambient_contains_arrows hS) hp

end StackMHS.Boundary.NCAtlas
