module

public import StackMHS.Hodge.Stack
public import StackMHS.Boundary.Basic
public import StackMHS.Weights.ConvergenceWeight
public import StackMHS.Weights.ConvergenceCellWeight
public import StackMHS.Weights.ConvergenceCellSimplicialComponents
public import StackMHS.Weights.ConvergenceCech
public import StackMHS.Weights.ConvergenceCriterion
public import StackMHS.Weights.ConvergenceClosedOne
public import StackMHS.Weights.SupportedInterior
public import StackMHS.Weights.ProjectiveExcision
public import StackMHS.Weights.ProjectiveDetector
public import StackMHS.Weights.ConvergenceCellSimplicialLow
public import StackMHS.Weights.ProjectiveNerve
public import StackMHS.Weights.FiniteTransferMHS
public import StackMHS.Weights.ConvergenceCochainMap

/-!
# The weight-zero row

Resolve extension by zero along a normal crossings boundary using ordered
branches and the sign action. Prove stalkwise exactness, then identify the
bottom row of the spectral sequence with augmented boundary cochains.
Use purity and strictness to identify its cohomology with W₀ of H_c.
-/
