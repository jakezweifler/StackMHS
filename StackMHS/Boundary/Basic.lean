module

public import StackMHS.Boundary.Chains
public import StackMHS.Boundary.Singular

/-!
# Augmented boundary cochains

Index the boundary by ordered distinct local branches. At level p take
alternating rational functions on the components, with the signed sum of
face pullbacks as differential. Level zero is the augmentation. Level k + 1
computes reduced cohomology in degree k.

Keep this construction independent of the moduli application. The comparison
with a particular symmetric Δ-complex belongs in the application.
-/
