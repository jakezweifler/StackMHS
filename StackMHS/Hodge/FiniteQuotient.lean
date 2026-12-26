module

public import StackMHS.Hodge.StackQuotient
public import StackMHS.Geometry.ActionSource
public import StackMHS.Hodge.FiniteActionMap

/-!
# Cohomology of the fppf quotient by a finite group

Let a finite group G act on X via a monoid homomorphism to scheme
endomorphisms. Take the pinned Stacks quotient of the actual action
groupoid. Its ordinary MHS is canonically the fixed substructure of
singular cohomology. Freeness is unnecessary with rational coefficients.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open StackMHS.Betti StackMHS.SFTStack

universe w

namespace StackMHS.FiniteAction

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {G J : Type}
    [Group G] [Finite G] [Group J] [Finite J]

section Algebraic

variable (hS : B.Contains S) {X Y : SFT S} (hX : B.Contains X.X) (hY : B.Contains Y.X)
    (a : G →* End X) (b : J →* End Y)

/-- The actual algebraic stack [X/G] of a finite symmetry group. -/
def stack : SFTStack.{w} B S hS :=
  quotient.{w} (G := groupoid a) hS hX (contains_arrows a hX)

/-- Comparison of the defining presentation with the functorial choice. -/
def stackIso [IsAffine S] :
    (Presentation.project S).obj (presentation a) ≅ toPresentation.obj (stack.{w} hS hX a) :=
  quotientIso.{w} (G := groupoid a) hS hX (contains_arrows a hX)

/-- The morphism of quotient stacks of an equivariant map.
The homomorphism of groups need not be injective or surjective. -/
def stackMap (φ : G →* J) (f : X ⟶ Y)
    (e : ∀ g, (a g).asHom ≫ f = f ≫ (b (φ g)).asHom) :
    stack.{w} hS hX a ⟶ stack.{w} hS hY b :=
  quotientMap.{w} (G := groupoid a) (H := groupoid b) hS hX (contains_arrows a hX)
    hY (contains_arrows b hY) (hom a b φ f e)

end Algebraic

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    (hS : B.Contains (Sp K)) {X : SchFT K} (hX : B.Contains X.X) (a : G →* End X)

/-- Rational ordinary cohomology of the quotient as an invariant sub-MHS. -/
def stackInvariants :
    H s i (stack.{w} hS hX a) ≅ MHSCat.of (singularInvariants s i a) :=
  quotientCohomology.{w} (G := groupoid a) s i hS hX (contains_arrows a hX) ≪≫
    invariantsIso s i a

/-- Purity when the scheme is smooth and projective.
This computation also applies to quotients with nontrivial stabilizers. -/
theorem stack_pure [Smooth X.π] [IsProjective X.π] (n : ℕ) :
    (H s n (stack.{w} hS hX a)).str.IsPure n := by
  have : Smooth (groupoid a).objects.hom := inferInstanceAs (Smooth X.π)
  have : IsProjective (groupoid a).objects.hom := inferInstanceAs (IsProjective X.π)
  exact quotient_smooth_projective.{w} (G := groupoid a) s hS hX (contains_arrows a hX) n

end StackMHS.FiniteAction
