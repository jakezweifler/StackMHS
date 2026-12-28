module

import StackMHS.Duality.AtlasEtaleDegree

open CategoryTheory AlgebraicGeometry
open StackMHS StackMHS.Boundary StackMHS.Boundary.NCAtlas StackMHS.Descent.Groupoid
open StackMHS.Betti.FiniteTransfer

#check degreeOpen_closed
#check mem_degreeOpen
#check source_degree_invariant
#check source_degree_pos
#check exists_source_partition

#print axioms StackMHS.Betti.FiniteTransfer.card_at_frame
#print axioms StackMHS.Betti.FiniteTransfer.degreeOpen_closed
#print axioms StackMHS.Betti.FiniteTransfer.mem_degreeOpen
#print axioms StackMHS.Betti.FiniteTransfer.card_degreeImm
#print axioms StackMHS.Betti.FiniteTransfer.sum_card_degreeImm
#print axioms StackMHS.Descent.Groupoid.source_degree_invariant
#print axioms StackMHS.Descent.Groupoid.source_degree_pos
#print axioms StackMHS.Boundary.NCAtlas.exists_source_partition

variable {K : Type} [Field K] (A : NCAtlas (Sp K))
    [IsSFT A.groupoid.objects.hom] [IsSFT A.groupoid.arrows.hom]
    (s : (Sp K).pt ℂ) [IsProper (source A.groupoid).hom]

-- The analytic degree indicators are invariant at both ends of each arrow.
example (n : ℕ) (z : (arrows A.groupoid).pt s) :
    Nat.card (fiber s (degreeImm s (source A.groupoid) n) ((source A.groupoid).pt z)) =
    Nat.card (fiber s (degreeImm s (source A.groupoid) n) ((target A.groupoid).pt z)) := by
  rw [card_degreeImm, card_degreeImm, source_degree_invariant]

-- The source degree cannot vanish since every object admits an identity arrow.
example (x : (objects A.groupoid).pt s) :
    x.val.support ∉ degreeOpen s (source A.groupoid) 0 := by
  rw [mem_degreeOpen]
  exact (source_degree_pos A.groupoid s x).ne'
