module

public import StackMHS.Betti.Singular.Wrapper
public import StackMHS.Betti.SheafComparison
public import StackMHS.Betti.Excision

/-!
# Rational Betti cohomology

`Betti.cohom ℚ X i` is singular cohomology and `Betti.relCohom` uses the
fiber of pullback. For finite formal complexes over a scheme, `Cell.HB`
uses the complex points over a chosen base point. See `Cell.singleB`,
`Cell.pairB` and `Cell.δB` in the OpenAI namespace.

`Cell.HBFinite.assembled` proves finite generation and flat base change. Comparison of the relative model on a compactification with
compactly supported cohomology remains to be proved.
-/
