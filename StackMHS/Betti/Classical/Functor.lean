/-
Adapted in part from OpenAI, openai/math, Apache License 2.0.
Revision 0364b3e06d1c3b91010358658966a9ae79491f15.
Source lean/OAI/AlgebraicTopology/Cohomology/Singular/Functor.lean.
Selected the pullback functors and their laws, generalized the universe,
and changed the imports and namespace for StackMHS on Lean 4.36.
-/
module

public import StackMHS.Betti.Classical.Basic

/-! # Functoriality of singular cochains and cohomology -/

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace StackMHS.Singular

universe u

variable {R : Type} [Ring R]

/-- Simplicial cochains depend contravariantly on the simplicial set. -/
def simplicialCochainsFunctor (M : ModuleCat.{u} R) :
    SSet.{u}ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  ((SSet.chainComplexFunctor ((ModuleCat.{u} R)ᵒᵖ)).obj (op M)).op ⋙
    HomologicalComplex.unopFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ)

/-- Pullback of cochains along a morphism of simplicial sets. -/
def simplicialPullback (M : ModuleCat.{u} R) {K L : SSet.{u}} (f : K ⟶ L) :
    simplicialCochains L M ⟶ simplicialCochains K M :=
  (simplicialCochainsFunctor M).map f.op

@[simp]
theorem simplicialPullback_id (M : ModuleCat.{u} R) (K : SSet.{u}) :
    simplicialPullback M (𝟙 K) = 𝟙 (simplicialCochains K M) :=
  (simplicialCochainsFunctor M).map_id (op K)

@[simp]
theorem simplicialPullback_comp (M : ModuleCat.{u} R)
    {K L N : SSet.{u}} (f : K ⟶ L) (g : L ⟶ N) :
    simplicialPullback M (f ≫ g) = simplicialPullback M g ≫ simplicialPullback M f :=
  (simplicialCochainsFunctor M).map_comp g.op f.op

/-- Singular cochains as a contravariant functor on topological spaces. -/
def singularCochainsFunctor (M : ModuleCat.{u} R) :
    TopCat.{u}ᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ :=
  TopCat.toSSet.op ⋙ simplicialCochainsFunctor M

/-- Pullback of singular cochains along a continuous map. -/
def singularPullback (M : ModuleCat.{u} R) {X Y : TopCat.{u}} (f : X ⟶ Y) :
    singularCochains M Y ⟶ singularCochains M X :=
  (singularCochainsFunctor M).map f.op

@[simp]
theorem singularPullback_id (M : ModuleCat.{u} R) (X : TopCat.{u}) :
    singularPullback M (𝟙 X) = 𝟙 (singularCochains M X) :=
  (singularCochainsFunctor M).map_id (op X)

@[simp]
theorem singularPullback_comp (M : ModuleCat.{u} R)
    {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    singularPullback M (f ≫ g) = singularPullback M g ≫ singularPullback M f :=
  (singularCochainsFunctor M).map_comp g.op f.op

/-- Pullback of singular cohomology classes along a continuous map. -/
def singularCohomologyPullback (M : ModuleCat.{u} R) {X Y : TopCat.{u}}
    (f : X ⟶ Y) (n : ℕ) : singularCohomology M Y n ⟶ singularCohomology M X n :=
  HomologicalComplex.homologyMap (singularPullback M f) n

@[simp]
theorem singularCohomologyPullback_id (M : ModuleCat.{u} R) (X : TopCat.{u}) (n : ℕ) :
    singularCohomologyPullback M (𝟙 X) n = 𝟙 (singularCohomology M X n) := by
  simp only [singularCohomologyPullback, singularPullback_id,
    HomologicalComplex.homologyMap_id]

@[simp]
theorem singularCohomologyPullback_comp (M : ModuleCat.{u} R)
    {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    singularCohomologyPullback M (f ≫ g) n =
      singularCohomologyPullback M g n ≫ singularCohomologyPullback M f n := by
  simp only [singularCohomologyPullback, singularPullback_comp,
    HomologicalComplex.homologyMap_comp]

/-- Singular cohomology in a fixed degree as a contravariant functor. -/
def singularCohomologyFunctor (M : ModuleCat.{u} R) (n : ℕ) :
    TopCat.{u}ᵒᵖ ⥤ ModuleCat.{u} R :=
  singularCochainsFunctor M ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) n

end StackMHS.Singular
