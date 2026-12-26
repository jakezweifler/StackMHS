module

import StackMHS.Boundary.TupleHomotopy

open StackMHS.Boundary StackMHS.Boundary.TupleDiagram

#print axioms Branches.average_mem
#print axioms Branches.average_fixed
#print axioms Branches.average_d
#print axioms Branches.inclusion_projection
#print axioms TupleDiagram.cone_d
#print axioms TupleDiagram.homotopy
#print axioms TupleDiagram.average_homology
#print axioms TupleDiagram.signedIso
#print axioms TupleDiagram.quasiIso_inclusion

/-- Repeating a label twice gives a zero edge. -/
example : (standard 1).branches.generator (n := 2) (fun _ => 0) = 0 :=
  (standard 1).branches.generator_eq_zero_of_odd
    (Branches.permSign_swap (show (0 : Fin 2) ≠ 1 by decide)) rfl

/-- Every standard tuple diagram, including the empty case, admits the comparison. -/
example (m : ℕ) : QuasiIso (standard m).branches.inclusion :=
  (standard m).quasiIso_inclusion
