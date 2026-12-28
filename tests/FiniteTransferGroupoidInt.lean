module

import StackMHS.Hodge.FiniteTransferGroupoidInt

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Groupoids
open StackMHS StackMHS.Descent.Groupoid StackMHS.GroupoidBetti
open StackMHS.Betti OAI.NumberTheory.Transcendence.Betti

#check objectRestrictionInt
#check objectRetractionInt
#check reynoldsInt
#check objectRestrictionInt_retraction
#check objectRetractionInt_restriction
#check objectRetractionInt_natural

#print axioms StackMHS.GroupoidBetti.isZero_of_neg
#print axioms StackMHS.GroupoidBetti.objectRestrictionInt_natural
#print axioms StackMHS.GroupoidBetti.objectRestrictionInt_retraction
#print axioms StackMHS.GroupoidBetti.objectRetractionInt_restriction
#print axioms StackMHS.GroupoidBetti.reynoldsInt_idempotent
#print axioms StackMHS.GroupoidBetti.objectSplittingInt
#print axioms StackMHS.GroupoidBetti.reynoldsInt_natural
#print axioms StackMHS.GroupoidBetti.objectRetractionInt_natural

variable {K : Type} [Field K] (s : K →+* ℂ)
    (G : GroupoidScheme (Sp K)) [IsSFT G.objects.hom] [IsSFT G.arrows.hom]

-- Negative-degree vanishing is independent of the source morphism.
example : IsZero (cohomology s (-1) G) := isZero_of_neg s G _ (by decide)

variable [IsProper (source G).hom] [Etale (source G).hom]

example : objectRestrictionInt s G (-1) ≫ objectRetractionInt s G (-1) = 𝟙 _ :=
  objectRestrictionInt_retraction s G _

example (n : ℕ) : objectRetractionInt s G n = objectRetraction s G n := rfl

-- The integer projector really acts by target pullback and source transfer.
example (i : ℤ) (x : cohom ℚ ((objects G).pt (Sp.pt s)) i) :
    MHSCat.hom (reynoldsInt s G i) x =
      FiniteTransfer.transferH (Sp.pt s) (source G) i
        (pullH ℚ ((target G).an (Sp.pt s)) i x) := rfl
