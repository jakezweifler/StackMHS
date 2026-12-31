module

public import StackMHS.Hodge.Classifying

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StackMHS
open StackMHS.FiniteAction StackMHS.SFTStack

#check @connectedInvariants
#check @stackConnected
#check @stack_vanish
#check @classifying
#check @classifyingZero
#check @classifying_vanish
#print axioms connectedInvariants
#print axioms singularConnected
#print axioms stackConnected
#print axioms stack_vanish
#print axioms point_contractible
#print axioms classifying
#print axioms classifyingZero
#print axioms classifying_vanish

namespace StackMHS.Examples.ClassifyingS3

universe w

variable {B : BigFppfSite.{0}} (hS : B.Contains (Sp ℂ))

/-- The stabilizer of the single point is the full nonabelian group S₃. -/
noncomputable def degreeZero :
    H (RingHom.id ℂ) 0 (classifying.{w} (Equiv.Perm (Fin 3)) hS) ≅ MHSCat.of (MHS.tate 0) :=
  classifyingZero (Equiv.Perm (Fin 3)) (RingHom.id ℂ) hS

theorem degreeTwo :
    IsZero (H (RingHom.id ℂ) 2 (classifying.{w} (Equiv.Perm (Fin 3)) hS)) :=
  classifying_vanish (Equiv.Perm (Fin 3)) (RingHom.id ℂ) hS (by decide)

#print axioms degreeZero
#print axioms degreeTwo

end StackMHS.Examples.ClassifyingS3
