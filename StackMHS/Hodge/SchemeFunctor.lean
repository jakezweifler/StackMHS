module

public import StackMHS.Hodge.Scheme

/-!
# Natural comparison of the cell and singular scheme functors

Identify the realization of a single cell with cohomology computed
by the singular complex. The isomorphism on both weight and Hodge
steps follows from its naturality in mixed Hodge structures.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)

@[reassoc] theorem singleIso_natural {X Y : SchFT K} (f : X ⟶ Y) :
    (schemeFunctor s i).map f.op ≫ (singleIso s i X).hom =
      (singleIso s i Y).hom ≫ (schemeCohomology s i).map f.op :=
  MHSCat.hom_ext (LinearMap.ext (Cell.singleB_pullB (Sp.pt s) ℚ i f))

def singleNatIso : schemeFunctor s i ≅ schemeCohomology s i :=
  NatIso.ofComponents (fun X => singleIso s i X.unop) (fun f => singleIso_natural s i f.unop)

@[simp] theorem singleNatIso_app (X : SchFT K) :
    (singleNatIso s i).app (op X) = singleIso s i X := rfl

end StackMHS.Betti
