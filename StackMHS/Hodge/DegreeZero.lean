module

public import StackMHS.Hodge.Tate
public import StackMHS.Betti.Singular.Point
public import StackMHS.Betti.Singular.PullH

/-!
# The type (0,0) structure on degree-zero singular cohomology

For spaces with finitely many path components, H⁰ with rational coefficients
is the space of rational functions on the set of path components. Give each
component the type of ℚ(0). Pullback is a morphism and, on path-connected
spaces, the constant class is an isomorphism from ℚ(0).

This is a degree-zero construction. Compatibility with a general geometric
construction of mixed Hodge structures will be a separate theorem.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Betti

namespace StackMHS.Betti

section Components

variable (X : Type) [TopologicalSpace X] [Finite (ZerothHomotopy X)]

/-- Finiteness follows directly from the calculation of singular H⁰. -/
scoped instance finiteH0 : FiniteDimensional ℚ (cohom ℚ X 0) :=
  (valueLinearEquiv (R := ℚ) (A := ℚ) (X := X)).symm.finiteDimensional

/-- The type (0,0) structure on H⁰ of X. -/
def h0 : MHS (cohom ℚ X 0) := MHS.tateSpace _ 0

theorem h0_pure : (h0 X).IsPure 0 :=
  MHS.isPure_tateSpace _ 0

section Maps

variable {X} {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
  [Finite (ZerothHomotopy Y)] [Finite (ZerothHomotopy Z)]

/-- The actual singular pullback in degree zero, lifted to rational MHS. -/
def pullH0 (f : C(X, Y)) : MHS.Hom (h0 Y) (h0 X) :=
  MHS.tateMap 0 (pullH ℚ f 0)

@[simp] theorem pullH0_id : pullH0 (.id X) = MHS.Hom.id (h0 X) :=
  MHS.Hom.ext (pullH_id ℚ 0)

@[simp] theorem pullH0_comp (f : C(Y, Z)) (g : C(X, Y)) :
    pullH0 (f.comp g) = (pullH0 g).comp (pullH0 f) :=
  MHS.Hom.ext (pullH_comp ℚ f g 0)

end Maps
end Components

variable (X : Type) [TopologicalSpace X] [PathConnectedSpace X]

/-- Constants as a morphism from the Tate line to degree-zero cohomology. -/
def constants : MHS.Hom (MHS.tate 0) (h0 X) :=
  MHS.tateMap 0 (constEquiv X ℚ ℚ).toLinearMap

/-- On a path-connected space every degree-zero class is constant. -/
def constantValue : MHS.Hom (h0 X) (MHS.tate 0) :=
  MHS.tateMap 0 (constEquiv X ℚ ℚ).symm.toLinearMap

@[simp] theorem constantValue_constants :
    (constantValue X).comp (constants X) = MHS.Hom.id (MHS.tate 0) :=
  MHS.Hom.ext (LinearMap.ext (constEquiv X ℚ ℚ).symm_apply_apply)

@[simp] theorem constants_constantValue :
    (constants X).comp (constantValue X) = MHS.Hom.id (h0 X) :=
  MHS.Hom.ext (LinearMap.ext (constEquiv X ℚ ℚ).apply_symm_apply)

@[simp] theorem pullH0_constants {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) :
    (pullH0 f).comp (constants Y) = constants X :=
  MHS.Hom.ext (LinearMap.ext (pullH_constClass ℚ f))

end StackMHS.Betti
