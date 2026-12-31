module

public import StackMHS.Boundary.FinitePair

/-!
# Notation and shared results for the curve examples

The proofs live in the library. Export the original example names here
so individual examples can still be imported and used independently.
-/

public section

namespace StackMHS.Examples

export Betti.First (points H1 multiplicity classical_rank classical_total classical_negative topTateIso)
export MHS (graded_rank weight_rank_iso)
export Boundary.FinitePair (component_card discrete_h1 finite_pair_rank)

end StackMHS.Examples
