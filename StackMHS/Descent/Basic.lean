module

public import StackMHS.Betti.Basic
public import StackMHS.Descent.CommonRefinement
public import StackMHS.Descent.DoubleCechScheme
public import StackMHS.Descent.BisimplicialStabilization

/-!
# Descent along an étale atlas

Use the Čech nerve of an atlas to compute rational cohomology. For a compactified
pair, pull back the closed substack at each level and totalize relative cochains.
Prove invariance under refinement before passing to the stack.
-/
