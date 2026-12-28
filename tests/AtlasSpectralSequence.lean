module

import StackMHS.Boundary.AtlasSpectralSequence

open AlgebraicGeometry CategoryTheory Opposite StackMHS StackMHS.Boundary
open NCAtlas
open StackMHS.Weights

#check @signedFirst
#check @signedFirst_d
#check @signedSecond
#check @signedPresentationAbutment
#print axioms FirstPage.interior
#print axioms FirstPage.lowerHomology
#print axioms FirstPage.upperHomology
#print axioms FirstPage.rowHomology
#print axioms FirstPage.compareHomology
#print axioms FirstPage.abutment
#print axioms signedRowsIso
#print axioms signedSequence
#print axioms signedFirst
#print axioms signedFirst_d
#print axioms signedSecond
#print axioms signedSequence_after
#print axioms signedAbutment
#print axioms signedPresentationAbutment

variable (A : NCAtlas (Sp ℂ)) [IsSFT A.groupoid.objects.hom]
    [IsSFT A.groupoid.arrows.hom]

-- Every fixed degree is computed by choosing that range. No smoothness of the divisor is used.
noncomputable example (n : ℕ) :
    Abutment (A.signedSequence (RingHom.id ℂ) n) n (A.stackRelative n) :=
  A.signedPresentationAbutment (RingHom.id ℂ) n n le_rfl

-- The differential out of degree N really lands on the geometric first page.
noncomputable example (p q : ℕ) :
    ((A.signedSequence (RingHom.id ℂ) (p+q)).page 1).X (p+1,q) ≅
      (A.distinctRow (RingHom.id ℂ) q).term (p+1) :=
  A.signedFirst (RingHom.id ℂ) (p+q) (p+1) q (by omega)

noncomputable example (p q : ℕ) :
    ((A.signedSequence (RingHom.id ℂ) (p+q)).page 2).X (p,q) ≅
      (A.distinctRow (RingHom.id ℂ) q).cochains.homology p :=
  A.signedSecond (RingHom.id ℂ) (p+q) p q le_rfl
