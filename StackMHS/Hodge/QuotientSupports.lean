module

public import StackMHS.Hodge.FiniteQuotient
public import StackMHS.Hodge.StackWeights
public import StackMHS.Boundary.RelativeGroupoidForget
public import StackMHS.Weights.SupportedProper

/-!
# Compact supports and interior cohomology for a finite quotient

For [X/G] with X compactifiable, take compact supports in the sense
of the relative nerve of an equivariant compactification. The map
forgetting supports lands in the ordinary stack MHS. Its image is pure
for X smooth and quasi-projective. Statements here concern a finite
quotient presentation. General intrinsic compact supports are separate.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open StackMHS.Betti StackMHS.SFTStack

universe w

namespace StackMHS

namespace FiniteAction

variable {B : BigFppfSite.{0}} {K G : Type} [Field K] [Group G] [Finite G]
    (s : K →+* ℂ) (i : ℤ) (hS : B.Contains (Sp K))
    {X : SchFT K} (hX : B.Contains X.X) (a : G →* End X)

/-- The comparison with the action groupoid before passing to invariants. -/
abbrev stackGroupoid :
    H s i (stack.{w} hS hX a) ≅ GroupoidBetti.cohomology s i (groupoid a) :=
  quotientCohomology.{w} (G := groupoid a) s i hS hX (contains_arrows a hX)

/-- Pullback from the quotient to its finite atlas on the underlying scheme. -/
def stackRestriction :
    H s i (stack.{w} hS hX a) ⟶ MHSCat.of (singularMHS s i X) :=
  (stackGroupoid s i hS hX a).hom ≫ restriction s i a

instance stackRestriction_mono : Mono (stackRestriction.{w} s i hS hX a) := by
  unfold stackRestriction
  infer_instance

theorem stack_lower [Smooth X.π] [IsQuasiProjective X.π] (m : ℤ) (hm : m < i) :
    (H s i (stack.{w} hS hX a)).str.W m = ⊥ :=
  MHSCat.weight_bot_of_mono (stackRestriction s i hS hX a) (scheme_smooth_lower s i X m hm)

theorem stack_upper [IsProper X.π] :
    (H s i (stack.{w} hS hX a)).str.W i = ⊤ :=
  MHSCat.weight_top_of_mono (stackRestriction s i hS hX a) (scheme_proper_upper s i X)

variable [Nonempty (Compactification X)]

/-- The weight bounds on compact supports do not require smoothness. -/
theorem support_weights :
    (compactlySupported s i a).str.W (-1) = ⊥ ∧
    (compactlySupported s i a).str.W i = ⊤ :=
  ⟨MHSCat.weight_bot_of_mono (supportRestriction s i a) (compactSupport_weights s i X).1,
    MHSCat.weight_top_of_mono (supportRestriction s i a) (compactSupport_weights s i X).2⟩

/-- Forget supports, taking values in the functor on actual stacks. -/
def stackForget :
    compactlySupported s i a ⟶ H s i (stack.{w} hS hX a) :=
  forgetCompact s i a ≫ (stackGroupoid s i hS hX a).inv

@[reassoc] theorem stackForget_restriction :
    stackForget.{w} s i hS hX a ≫ stackRestriction.{w} s i hS hX a =
      supportRestriction s i a ≫ forgetSupport s i X := by
  rw [stackForget, stackRestriction, Category.assoc, Iso.inv_hom_id_assoc,
    forgetCompact_restriction]

theorem stackForget_proper [IsProper X.π] : IsIso (stackForget.{w} s i hS hX a) := by
  have := forgetCompact_proper s i a
  unfold stackForget
  infer_instance

/-- Interior cohomology of the quotient in the ordinary stack cohomology. -/
abbrev stackInterior := (MHSCat.hom (stackForget.{w} s i hS hX a)).image

/-- The image of compact supports in ordinary cohomology is pure in degree i. -/
theorem stackInterior_pure [Smooth X.π] [IsQuasiProjective X.π] :
    (stackInterior.{w} s i hS hX a).IsPure i :=
  MHS.Hom.image_pure_of_bounds _ (support_weights s i a).2 (stack_lower s i hS hX a)

end FiniteAction

end StackMHS
