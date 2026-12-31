/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 0364b3e06d1c3b91010358658966a9ae79491f15.
Source lean/OAI/AlgebraicTopology/Cohomology/Singular/Basic.lean.
Selected the cochain definitions, generalized the universes for Lean 4.36,
changed namespace and added the rational specialization.
Earlier version in jakezweifler/moduli-of-curves, Moduli/Nonvanishing/Betti/Singular.lean
(local draft, Git blob e3958371c076fe8f3b928b2e879fe6ad5e384f27).
-/
module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Classical singular cohomology

Mathlib constructs simplicial chains by coproducts. In the opposite category
of modules these coproducts are products, so cochains can be evaluated on
every simplex without a support restriction. The file `Evaluation` proves the
alternating face formula. The coefficient lift just puts ℚ in the universe
of the space.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace StackMHS.Singular

variable {R : Type} [Ring R]

/-- Chains of a simplicial set in the opposite category of coefficient modules. -/
abbrev oppositeSimplicialChains (K : SSet.{u}) (M : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R)ᵒᵖ ℕ :=
  K.chainComplex (op M)

/-- Ordinary simplicial cochains: degree `n` consists of all coefficient-valued
functions on the `n`-simplices. See `Evaluation` for the function description. -/
abbrev simplicialCochains (K : SSet.{u}) (M : ModuleCat.{u} R) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  (oppositeSimplicialChains K M).unop

/-- Genuine continuous singular `n`-simplices of a topological space. -/
abbrev singularSimplices (X : TopCat.{u}) (n : ℕ) : Type u :=
  (TopCat.toSSet.obj X) _⦋n⦌

/-- Unnormalized singular cochains, formed from the genuine singular simplicial set. -/
abbrev singularCochains (M : ModuleCat.{u} R) (X : TopCat.{u}) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  simplicialCochains (TopCat.toSSet.obj X) M

/-- Singular cohomology with coefficients in the indicated module. -/
abbrev singularCohomology (M : ModuleCat.{u} R) (X : TopCat.{u}) (n : ℕ) :
    ModuleCat.{u} R :=
  (singularCochains M X).homology n

end StackMHS.Singular

namespace StackMHS

/-- Classical rational singular cohomology in degree `k`. -/
abbrev HsingQ (X : TopCat.{u}) (k : ℕ) : ModuleCat.{u} ℚ :=
  Singular.singularCohomology (ModuleCat.of ℚ (ULift.{u} ℚ)) X k

end StackMHS
