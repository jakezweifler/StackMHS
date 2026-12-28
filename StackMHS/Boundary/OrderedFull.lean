module

public import StackMHS.Boundary.OrderedRepeats
public import StackMHS.Boundary.NormalCrossings
public import StackMHS.Boundary.TupleHomotopy

/-!
# The full diagram of ordered tuples of branches

The complete fibre powers admit all reindexing maps. These maps descend
through the chart coequalizer. The distinct loci give a morphism into this
diagram on restricting to injections.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace StackMHS.Boundary

namespace Ordered

variable {B X B' X' : Scheme.{u}}

/-- All ordered tuples, including those on partial diagonals. -/
def fullPower (ν : B ⟶ X) : TupleDiagram.{u} where
  Cell n := ConnectedComponents (fibrePower ν n)
  pull f := (powerMap ν f).continuous.connectedComponentsMap
  pull_id {n} c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [powerMap_id]
    rfl
  pull_comp {l m n} f g c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [← powerMap_comp]
    rfl

/-- Include the components of the distinct open into the complete tuple diagram. -/
def includeDistinct (ν : B ⟶ X) [IsSeparated ν] :
    Branches.Hom (ofNormalization ν) (fullPower ν).branches where
  app n := includeComponents ν n
  naturality := includeComponents_select ν

variable {ν : B ⟶ X} {μ : B' ⟶ X'} {b : B ⟶ B'} {a : X ⟶ X'}
    (h : IsPullback ν b a μ)

theorem fullPower_naturality {m n : ℕ} (f : Fin m → Fin n) (c : (fullPower ν).Cell n) :
    (fibrePowerBaseChangeMap h m).continuous.connectedComponentsMap ((fullPower ν).pull f c) =
      (fullPower μ).pull f ((fibrePowerBaseChangeMap h n).continuous.connectedComponentsMap c) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  change ConnectedComponents.mk ((powerMap ν f ≫ fibrePowerBaseChangeMap h m) x) =
    ConnectedComponents.mk ((fibrePowerBaseChangeMap h n ≫ powerMap μ f) x)
  rw [powerMap_baseChange]

/-- The change of chart on complete tuples. -/
def fullChartMap : Branches.Hom (fullPower ν).branches (fullPower μ).branches where
  app n := (fibrePowerBaseChangeMap h n).continuous.connectedComponentsMap
  naturality f := fullPower_naturality h f

@[simp] theorem includeDistinct_chartMap [IsSeparated ν] [IsSeparated μ]
    (n : ℕ) (x : (ofNormalization ν).Cell n) :
    (includeDistinct μ).app n ((chartMap h).app n x) =
      (fullChartMap h).app n ((includeDistinct ν).app n x) :=
  includeComponents_transport h n x

end Ordered

namespace NCAtlas

open Ordered

variable {S : Scheme.{u}} (A : NCAtlas S)

abbrev fullSourceMap : Branches.Hom (fullPower A.overlapMap).branches
    (fullPower A.branchMap).branches := fullChartMap A.sourceSquare

abbrev fullTargetMap : Branches.Hom (fullPower A.overlapMap).branches
    (fullPower A.branchMap).branches := fullChartMap A.targetSquare

/-- Ordered tuples up to equality on overlaps, with repeated labels allowed. -/
def fullBoundary : Branches.{u} := Branches.coequalizer A.fullSourceMap A.fullTargetMap

def fullProjection : Branches.Hom (fullPower A.branchMap).branches A.fullBoundary :=
  Branches.project _ _

theorem fullProjection_surjective (n : ℕ) : Function.Surjective (A.fullProjection.app n) :=
  Branches.project_surjective _ _ _

theorem fullProjection_equalizes {n : ℕ} (x : (fullPower A.overlapMap).Cell n) :
    A.fullProjection.app n (A.fullSourceMap.app n x) =
      A.fullProjection.app n (A.fullTargetMap.app n x) :=
  Branches.project_eq A.fullSourceMap A.fullTargetMap (n := n) x

/-- Extend the full symmetric complex by the diagonal maps. -/
def fullDiagram : TupleDiagram.{u} where
  Cell := A.fullBoundary.Cell
  pull {m n} f := Function.Coequalizer.desc (A.fullSourceMap.app n) (A.fullTargetMap.app n)
    (A.fullProjection.app m ∘ (fullPower A.branchMap).pull f) (by
      funext x
      change A.fullProjection.app m ((fullPower A.branchMap).pull f
          ((fibrePowerBaseChangeMap A.sourceSquare n).continuous.connectedComponentsMap x)) =
        A.fullProjection.app m ((fullPower A.branchMap).pull f
          ((fibrePowerBaseChangeMap A.targetSquare n).continuous.connectedComponentsMap x))
      rw [← fullPower_naturality, ← fullPower_naturality]
      exact A.fullProjection_equalizes _)
  pull_id {m} x := by
    obtain ⟨c, rfl⟩ := A.fullProjection_surjective m x
    change A.fullProjection.app m ((fullPower A.branchMap).pull id c) = _
    rw [TupleDiagram.pull_id]
  pull_comp {l m n} f g x := by
    obtain ⟨c, rfl⟩ := A.fullProjection_surjective n x
    exact congrArg (A.fullProjection.app l) ((fullPower A.branchMap).pull_comp f g c)

theorem fullDiagram_branches : A.fullDiagram.branches = A.fullBoundary := rfl

@[simp] theorem fullProjection_pull {m n : ℕ} (f : Fin m → Fin n)
    (x : (fullPower A.branchMap).Cell n) :
    A.fullProjection.app m ((fullPower A.branchMap).pull f x) =
      A.fullDiagram.pull f (A.fullProjection.app n x) := rfl

/-- The geometric inclusion descends to the chart coequalizer. -/
def boundaryInclusion : Branches.Hom A.boundary A.fullBoundary :=
  Branches.descend A.sourceMap A.targetMap
    (A.fullProjection.comp (includeDistinct A.branchMap)) (by
      intro n x
      change A.fullProjection.app n ((includeDistinct A.branchMap).app n
          ((chartMap A.sourceSquare).app n x)) =
        A.fullProjection.app n ((includeDistinct A.branchMap).app n
          ((chartMap A.targetSquare).app n x))
      rw [includeDistinct_chartMap, includeDistinct_chartMap]
      exact A.fullProjection_equalizes _)

@[simp] theorem boundaryInclusion_chartProjection (n : ℕ)
    (x : (ofNormalization A.branchMap).Cell n) :
    A.boundaryInclusion.app n (A.chartProjection.app n x) =
      A.fullProjection.app n ((includeDistinct A.branchMap).app n x) := rfl

end NCAtlas
end StackMHS.Boundary
