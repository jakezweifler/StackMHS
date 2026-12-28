module

public import StackMHS.Boundary.OrderedBaseChange
public import StackMHS.Boundary.BranchCoequalizer
public import Mathlib.Topology.Connected.TotallyDisconnected
public import StacksFrontier.AlgebraicGeometry.Etale.NormalCrossings.Defs
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic

/-!
# The symmetric complex of a normal crossings divisor

Adapted from `Moduli/Geometry/BoundaryComplex.lean` in jakezweifler/moduli-of-curves,
Git blob `a4ce62f3b10e9f525964bee9c605ed5f90a42bb7`. See Chan–Galatius–Payne,
*Tropical curves, graph complexes, and top weight cohomology of M_g*, §5.

Use `Branches` throughout, including the augmentation at zero. Its left
permutation action precomposes a tuple with the inverse permutation.
Take connected components of the ordered open subschemes, then the
coequalizer on each level for the two maps of the étale presentation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Stacks.Divisors Stacks.Groupoids

universe u

namespace StackMHS.Boundary

namespace Ordered

variable {B X B' X' : Scheme.{u}}

/-- Take the connected components of the actual ordered schemes. -/
def ofNormalization (ν : B ⟶ X) [IsSeparated ν] : Branches.{u} where
  Cell n := ConnectedComponents (distinctOpen ν n).toScheme
  pull f := (select ν f).continuous.connectedComponentsMap
  pull_refl {n} x := by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [select_refl]
    rfl
  pull_trans {l m n} f g x := by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
    rw [← select_trans]
    rfl

/-- A Cartesian square gives a map of the actual ordered complexes. -/
def chartMap {ν : B ⟶ X} {μ : B' ⟶ X'} [IsSeparated ν] [IsSeparated μ]
    {b : B ⟶ B'} {a : X ⟶ X'} (h : IsPullback ν b a μ) :
    Branches.Hom (ofNormalization ν) (ofNormalization μ) where
  app n := (transport h n).continuous.connectedComponentsMap
  naturality {m n} f x := by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe x
    change ConnectedComponents.mk ((select ν f ≫ transport h m) z) =
      ConnectedComponents.mk ((transport h n ≫ select μ f) z)
    rw [select_transport]

/-- The map on connected components attached to a scheme isomorphism. -/
def componentEquiv (e : B ≅ X) : ConnectedComponents B ≃ ConnectedComponents X where
  toFun := e.hom.continuous.connectedComponentsMap
  invFun := e.inv.continuous.connectedComponentsMap
  left_inv x := by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
    change ConnectedComponents.mk ((e.hom ≫ e.inv) a) = _
    rw [e.hom_inv_id]
    rfl
  right_inv x := by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe x
    change ConnectedComponents.mk ((e.inv ≫ e.hom) a) = _
    rw [e.inv_hom_id]
    rfl

def augmentationEquiv (ν : B ⟶ X) [IsSeparated ν] :
    (ofNormalization ν).Cell 0 ≃ ConnectedComponents X :=
  componentEquiv (augmentationIso ν)

def verticesEquiv (ν : B ⟶ X) [IsSeparated ν] :
    (ofNormalization ν).Cell 1 ≃ ConnectedComponents B :=
  componentEquiv (vertexIso ν)

variable [IsLocallyNoetherian X] [IsLocallyNoetherian X']

/-- This construction also makes sense before checking normal crossings. -/
abbrev ofDivisor (D : X.IdealSheafData) : Branches.{u} :=
  ofNormalization (normalizationToAmbient D)

def etaleChartMap (a : X ⟶ X') [Etale a] (D : X'.IdealSheafData) :
    Branches.Hom (ofDivisor (D.comap a)) (ofDivisor D) :=
  chartMap (normalizationSquare a D)

end Ordered

/-- An étale presentation carrying an invariant reduced normal crossings
divisor. These are the geometric fields of the atlas in
`Moduli/Curves/PointedBoundaryAtlas.lean` (blob
`b69b3df80bf2de86c230c4920b47936063247bc5` in jakezweifler/moduli-of-curves).
Site membership, the identification with any particular stack, and the
finiteness and separatedness conditions on a Betti realization are separate. -/
structure NCAtlas (S : Scheme.{u}) where
  groupoid : GroupoidScheme S
  locallyNoetherian : IsLocallyNoetherian groupoid.objects.left
  etaleSource : Etale groupoid.source.left
  etaleTarget : Etale groupoid.target.left
  divisor : groupoid.objects.left.IdealSheafData
  reduced : IsReduced divisor.subscheme
  normalCrossings : @IsNormalCrossingsDivisor _ locallyNoetherian divisor
  invariant : IsInvariantClosedSubscheme groupoid divisor

namespace NCAtlas

open Ordered

variable {S : Scheme.{u}} (A : NCAtlas S)

attribute [scoped instance] locallyNoetherian etaleSource etaleTarget reduced

scoped instance arrowsNoetherian : IsLocallyNoetherian A.groupoid.arrows.left :=
  LocallyOfFiniteType.isLocallyNoetherian A.groupoid.source.left

abbrev branchMap := normalizationToAmbient A.divisor
abbrev overlapDivisor := A.divisor.comap A.groupoid.source.left
abbrev overlapMap := normalizationToAmbient A.overlapDivisor

/-- Map of normalizations for an étale pullback with specified divisor. -/
def liftBranch {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Etale f] {D : X.IdealSheafData} (E : Y.IdealSheafData)
    (e : D = E.comap f) : divisorNormalizationScheme D ⟶ divisorNormalizationScheme E := by
  subst D
  exact comapNormalizationMap f E

theorem liftBranch_square {X Y : Scheme.{u}} [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) [Etale f] {D : X.IdealSheafData} (E : Y.IdealSheafData)
    (e : D = E.comap f) :
    IsPullback (normalizationToAmbient D) (liftBranch f E e) f (normalizationToAmbient E) := by
  subst D
  exact normalizationSquare f E

theorem sourceSquare : IsPullback A.overlapMap
    (liftBranch A.groupoid.source.left A.divisor rfl) A.groupoid.source.left A.branchMap :=
  liftBranch_square _ _ rfl

theorem targetSquare : IsPullback A.overlapMap
    (liftBranch A.groupoid.target.left A.divisor A.invariant.symm)
    A.groupoid.target.left A.branchMap :=
  liftBranch_square _ _ A.invariant.symm

abbrev sourceMap : Branches.Hom (ofNormalization A.overlapMap) (ofNormalization A.branchMap) :=
  chartMap A.sourceSquare

abbrev targetMap : Branches.Hom (ofNormalization A.overlapMap) (ofNormalization A.branchMap) :=
  chartMap A.targetSquare

/-- The augmented symmetric boundary complex on the actual ordered branches. -/
def boundary : Branches.{u} := Branches.coequalizer A.sourceMap A.targetMap

theorem boundary_eq_coequalizer :
    A.boundary = Branches.coequalizer A.sourceMap A.targetMap := rfl

def chartProjection : Branches.Hom (ofNormalization A.branchMap) A.boundary :=
  Branches.project _ _

theorem chartProjection_surjective (n : ℕ) : Function.Surjective (A.chartProjection.app n) :=
  Branches.project_surjective _ _ _

theorem chartProjection_equalizes {n : ℕ} (x : (ofNormalization A.overlapMap).Cell n) :
    A.chartProjection.app n (A.sourceMap.app n x) =
      A.chartProjection.app n (A.targetMap.app n x) :=
  Branches.project_eq _ _ x

end NCAtlas
end StackMHS.Boundary
