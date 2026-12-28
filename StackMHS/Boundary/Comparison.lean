module

public import StackMHS.Weights.Basic
public import StackMHS.Duality.Basic
public import StackMHS.Boundary.TowerComparison
public import StackMHS.Boundary.Compactified
public import StackMHS.Boundary.UnionRanks
public import StackMHS.Boundary.ClosedWeights
public import StackMHS.Boundary.ActionNerve
public import StackMHS.Boundary.PresentationComparison
public import StackMHS.Boundary.Poincare
public import StackMHS.Boundary.FilteredPoincare
public import StackMHS.Boundary.RelativeLocalization
public import StackMHS.Boundary.RelativeGroupoid
public import StackMHS.Boundary.RelativeGroupoidForget
public import StackMHS.Boundary.RelativeGroupoidProper
public import StackMHS.Boundary.RelativeWeights
public import StackMHS.Hodge.FiniteTransferCech
public import StackMHS.Boundary.SingularComparison

/-!
# From the weight-zero row to boundary homology

For r + (k + 1) = 2d, transpose the injection from reduced boundary cohomology
in degree k into H_c^(k+1) using rational Poincaré duality. Identify the dual
of reduced boundary cohomology with reduced boundary homology using finiteness.
The resulting map from H^r is the desired surjection.
-/
