module

import StackMHS.Hodge.Triple
import StackMHS.Geometry.Mixed

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open StackMHS StackMHS.Betti

#check @Triple.exact_delta_left
#check @Triple.longExact
#check @MHSCat.LongExact.of_iso

#print axioms Triple.exact_delta_left
#print axioms Triple.exact_left_right
#print axioms Triple.exact_right_delta
#print axioms Triple.longExact
#print axioms relativeLES
#print axioms MHSCat.LongExact.of_iso
#print axioms MHSCat.LongExact.weight
#print axioms MHSCat.LongExact.grWeight
#print axioms MHSCat.LongExact.hodge

variable {K : Type} [Field K] (s : K →+* ℂ) {D E X : SchFT K}
    (u : D ⟶ E) (v : E ⟶ X) (t : D ⟶ X) (e : u ≫ v = t)

example (i n : ℤ) :
    Function.Exact ((MHSCat.hom (Triple.first s u v t e i)).weightMap n)
      ((MHSCat.hom (Triple.second s u v t e i)).weightMap n) :=
  ((Triple.longExact s u v t e).weight n).mid i

example (i p : ℤ) :
    Function.Exact ((MHSCat.hom (Triple.second s u v t e i)).hodgeMap p)
      ((MHSCat.hom (Triple.connecting s u v (i := i) rfl)).hodgeMap p) :=
  ((Triple.longExact s u v t e).hodge p).right rfl
