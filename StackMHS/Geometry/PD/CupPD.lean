/-
Adapted from OpenAI, openai/math, Apache License 2.0.
Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
Source lean/OAI/NumberTheory/Transcendence/Geo/PD/CupPD.lean.
StackMHS port to Lean 4.36.0. Updated sibling imports.
-/
module

public import StackMHS.Betti.Singular.Cup
public import StackMHS.Betti.An.Arrow
public import StackMHS.Geometry.Smooth.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! # Contract: Poincaré duality in the smooth proper case -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Betti

open AlgebraicGeometry

def CupPD : Prop :=
  ∀ {K : Type} [Field K] (s : K →+* ℂ) (X : SchFT K) (d : ℕ),
    IsProper X.π → Smooth X.π → (∀ x, X.π.rdim x = d) →
    ∃ vol : cohom ℂ (X.pt (Sp.pt s)) (2*d) →ₗ[ℂ] ℂ,
      ∀ (i j : ℤ) (h : i+j=2*d), Function.Bijective ((cupH h).flip.compr₂ vol)

end OAI.NumberTheory.Transcendence.Betti
