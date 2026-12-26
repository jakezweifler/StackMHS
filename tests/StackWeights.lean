module

import StackMHS.Hodge.QuotientInterior

open AlgebraicGeometry CategoryTheory StackMHS StackMHS.SFTStack StackMHS.FiniteAction
open StackMHS.Betti

#check @SFTStack.compute
#check @SFTStack.computeBottom
#check @SFTStack.smoothPresentation_lower
#check @SFTStack.smoothPresentation_pure
#check @FiniteAction.stackInterior_pure
#check @FiniteAction.stackInteriorIso
#print axioms SFTStack.computeZero
#print axioms SFTStack.computeBottom
#print axioms SFTStack.properPresentation_upper
#print axioms SFTStack.restrict_retract
#print axioms SFTStack.retract_restrict
#print axioms SFTStack.weightSplitting
#print axioms SFTStack.gradedSplitting
#print axioms SFTStack.smoothPresentation_lower
#print axioms SFTStack.smoothPresentation_pure
#print axioms FiniteAction.stack_lower
#print axioms FiniteAction.stack_upper
#print axioms FiniteAction.support_weights
#print axioms FiniteAction.stackForget_restriction
#print axioms FiniteAction.stackForget_proper
#print axioms FiniteAction.stackInterior_pure
#print axioms MHS.Hom.map_invariants_eq
#print axioms MHSCat.subIso
#print axioms FiniteAction.supportRestriction_range
#print axioms FiniteAction.fixedInterior_sub
#print axioms FiniteAction.interiorRestriction_range
#print axioms FiniteAction.stackInteriorIso

universe w

variable {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ)) {G : Type} [Group G] [Finite G]
    {X : SchFT ℂ} (hX : B.Contains X.X) (a : G →* End X) [Nonempty (Compactification X)]

/-- On a smooth quasi-projective quotient the image has precisely
the weight expected from its cohomological degree. -/
example [Smooth X.π] [IsQuasiProjective X.π] :
    (stackInterior.{w} (RingHom.id ℂ) 2 hS hX a).W 1 = ⊥ ∧
    (stackInterior.{w} (RingHom.id ℂ) 2 hS hX a).W 2 = ⊤ :=
  ⟨(stackInterior_pure.{w} (RingHom.id ℂ) 2 hS hX a).below 1 (by decide),
    (stackInterior_pure.{w} (RingHom.id ℂ) 2 hS hX a).above 2 le_rfl⟩

/-- In the proper case no classes are lost. -/
example [IsProper X.π] (i : ℤ) :
    IsIso (stackForget.{w} (RingHom.id ℂ) i hS hX a) :=
  stackForget_proper.{w} (RingHom.id ℂ) i hS hX a
