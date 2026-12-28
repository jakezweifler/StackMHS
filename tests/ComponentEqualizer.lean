import StackMHS.Hodge.ComponentEqualizerRow

open CategoryTheory AlgebraicGeometry Opposite
open StackMHS StackMHS.Betti StackMHS.Betti.ComponentEqualizer
open StackMHS.Descent.SimplicialBetti
open scoped Simplicial

#check ComponentEqualizer.components
#check ComponentEqualizer.zeroEquiv
#check ComponentEqualizer.zeroEquiv_naturality
#check ComponentEqualizer.zeroIso
#check ComponentEqualizer.zeroIso_linear
#check ComponentEqualizer.rowIso
#check ComponentEqualizer.rowIso_naturality

#print axioms StackMHS.Betti.ComponentEqualizer.schemeValues_pull
#print axioms StackMHS.Betti.ComponentEqualizer.finiteComponents
#print axioms StackMHS.Betti.ComponentEqualizer.zeroEquiv
#print axioms StackMHS.Betti.ComponentEqualizer.zeroEquiv_naturality
#print axioms StackMHS.Betti.ComponentEqualizer.zeroIso
#print axioms StackMHS.Betti.ComponentEqualizer.zeroIso_linear
#print axioms StackMHS.Betti.ComponentEqualizer.zeroNatIso
#print axioms StackMHS.Betti.ComponentEqualizer.cochains_d_apply
#print axioms StackMHS.Betti.ComponentEqualizer.rowIso
#print axioms StackMHS.Betti.ComponentEqualizer.rowIso_naturality

-- Simplicial H⁰ yields equal values on the two ends of every arrow.
example (Z : SimplicialObject (SchFT ℂ)) (a : HB complexBasePoint ℚ Z 0)
    (x : ConnectedComponents (Z _⦋1⦌).X) :
    zeroEquiv Z a (ComponentEqualizer.mk Z (onComponents (Z.δ (0 : Fin 2)) x)) =
      zeroEquiv Z a (ComponentEqualizer.mk Z (onComponents (Z.δ (1 : Fin 2)) x)) :=
  congrArg (zeroEquiv Z a) (ComponentEqualizer.condition Z x)

-- Degree zero of the outer alternating coface complex.
example (Y : SimplicialObject (SimplicialObject (SchFT ℂ)))
    (a : components (Y _⦋0⦌) → ℚ) (x : components (Y _⦋1⦌)) :
    (((cochains Y).d 0 1).hom a : components (Y _⦋1⦌) → ℚ) x =
      a (ComponentEqualizer.map (Y.δ (0 : Fin 2)) x) -
        a (ComponentEqualizer.map (Y.δ (1 : Fin 2)) x) := by
  rw [cochains_d_apply Y 0]
  simp [Fin.sum_univ_two, sub_eq_add_neg]
