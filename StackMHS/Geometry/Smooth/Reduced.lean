/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/Smooth/Reduced.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StackMHS.Geometry.Shared.Smooth

/-! # Smooth over reduced implies reduced -/

public section

open CategoryTheory

namespace AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

lemma Smooth.isReduced (f : X ⟶ Y) [Smooth f] [IsReduced Y] : IsReduced X := by
  refine @isReduced_of_isReduced_stalk X fun x => ?_
  obtain ⟨U,hU,V,hV,hx,e,_⟩ := Smooth.exists_isStandardSmooth f x
  have h : _root_.IsReduced Γ(X,V) := by
    let := (f.appLE U V e).hom.toAlgebra
    have : Algebra.Smooth Γ(Y,U) Γ(X,V) :=
      RingHom.smooth_algebraMap.mp (Smooth.smooth_appLE f hU hV e)
    exact OAI.NumberTheory.Transcendence.isReduced_of_smooth Γ(Y,U) Γ(X,V)
  exact @isReduced_localizationPreserves _ _ _ _ _ (_) (hV.isLocalization_stalk ⟨x,hx⟩) h

end AlgebraicGeometry
