module

public import StackMHS.Hodge.DegreeZero
public import StackMHS.Hodge.Isomorphism
public import StackMHS.Betti.Singular.Wrapper
public import StackMHS.Betti.Finiteness
import Mathlib.LinearAlgebra.StdBasis

/-!
# Degree zero for a single scheme

Compare the degree-zero structure on the Betti cohomology of a single
scheme with the one on singular cohomology of its complex points. The
finite component property follows from the finite-dimensional Betti calculation.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace StackMHS.Betti

variable {S : Scheme.{0}} (s : S.pt ℂ) (A : SFT S)

/-- A separated scheme of finite type has only finitely many path components
in each fiber of complex points. The characteristic functions of components
are linearly independent in H⁰. -/
scoped instance finitePathComponents : Finite (ZerothHomotopy (A.pt s)) := by
  classical
  let e := (Cell.singleB s ℚ 0 A).trans
    (OAI.NumberTheory.Transcendence.Betti.valueLinearEquiv (R := ℚ))
  let : FiniteDimensional ℚ (ZerothHomotopy (A.pt s) → ℚ) := e.finiteDimensional
  exact (Pi.linearIndependent_single_one (ZerothHomotopy (A.pt s)) ℚ).finite

/-- Type (0,0) on the actual degree-zero Betti group of a single scheme. -/
def singleH0 : MHS ((Cell.single A).HB s ℚ 0) :=
  MHS.tateSpace _ 0

theorem singleH0_pure : (singleH0 s A).IsPure 0 :=
  MHS.isPure_tateSpace _ 0

/-- Compare with singular cohomology of the fiber of complex points. -/
def compareH0 : MHS.Hom (singleH0 s A) (h0 (A.pt s)) :=
  MHS.tateMap 0 (Cell.singleB s ℚ 0 A).toLinearMap

theorem compareH0_bijective : Function.Bijective (compareH0 s A).toLinearMap :=
  (Cell.singleB s ℚ 0 A).bijective

/-- The inverse comparison is also an MHS morphism. -/
def fromH0 : MHS.Hom (h0 (A.pt s)) (singleH0 s A) :=
  (compareH0 s A).inverse (compareH0_bijective s A)

@[simp] theorem fromH0_compareH0 :
    (fromH0 s A).comp (compareH0 s A) = MHS.Hom.id (singleH0 s A) :=
  (compareH0 s A).inverse_comp _

@[simp] theorem compareH0_fromH0 :
    (compareH0 s A).comp (fromH0 s A) = MHS.Hom.id (h0 (A.pt s)) :=
  (compareH0 s A).comp_inverse _

variable {A} {B : SFT S}

/-- Pullback on the single-scheme model. -/
def singlePullH0 (f : A ⟶ B) : MHS.Hom (singleH0 s B) (singleH0 s A) :=
  MHS.tateMap 0 (Cell.pullB s ℚ 0 (Cell.singleMap f))

/-- Naturality is the actual square comparing cell pullback and singular pullback. -/
theorem compareH0_natural (f : A ⟶ B) :
    (compareH0 s A).comp (singlePullH0 s f) =
      (pullH0 (f.an s)).comp (compareH0 s B) :=
  MHS.Hom.ext (LinearMap.ext (Cell.singleB_pullB s ℚ 0 f))

end StackMHS.Betti
