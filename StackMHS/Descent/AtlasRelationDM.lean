module

public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteEtaleAtlasQuasiSeparated
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteProperQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Stacks.AffineMorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.DeligneMumfordPresentationUnconditional
public import StacksFrontier.AlgebraicGeometry.Stacks.DiagonalStructureMorphismComparison
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationSmallerBaseDMAndSeparated
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationTrivialImplications

/-!
# Finite diagonal of a separated Deligne–Mumford stack

The étale atlas of Stacks 03YO implies the DM criterion on the
diagonal. This gives local quasi-finiteness. Separatedness over the
base gives properness. On every base change along a scheme point,
Stacks 0A4X and 04NZ give finiteness and hence affineness. This proof
also applies to separated quasi-DM stacks.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Stack

universe w

namespace StackMHS.Descent.AtlasRelation

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    (X : AlgebraicStacks.{0,w} B S hS)

/-- Finiteness of the diagonal for any separated quasi-DM stack over the base. -/
theorem finite_diagonal_quasiDM (hDM : IsQuasiDMOver B S hS X)
    (hsep : IsSeparatedOver B S hS X) :
    RelativeProperty B S hS (Space.finiteMorphismProperty B S hS)
      (Stack.diagonal.{0,0,1} B S hS X.val) := by
  apply (relativeProperty_diagonal_iff_relativeDiagonal_structureMorphism B S hS X
    (Space.finiteMorphismProperty B S hS)).mpr
  intro U y hy F hF he
  let G := (spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj ⟨F, hF⟩
  exact Space.isFinite_of_isProper_of_isLocallyQuasiFinite B S hS G.property
    (isAlgebraicSpace_yoneda B S hS U) (algebraicSpaceMap B S hS U G).hom
    (hsep U y hy F hF he) (hDM U y hy F hF he)

/-- An étale surjective atlas implies the diagonal criterion over the given base. -/
theorem dm_over (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val) : IsDMOver B S hS X :=
  AlgebraicStacks.isDMOver_of_isAbsolutelyDM B S hS B.contains_terminal X
    (isAbsolutelyDM_of_isDeligneMumfordStack B S hS B.contains_terminal X hDM)

/-- A separated Deligne–Mumford stack has finite diagonal over the base. -/
theorem finite_diagonal (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val)
    (hsep : IsSeparatedOver B S hS X) :
    RelativeProperty B S hS (Space.finiteMorphismProperty B S hS)
      (Stack.diagonal.{0,0,1} B S hS X.val) :=
  finite_diagonal_quasiDM X (AlgebraicStacks.isQuasiDM_of_isDM B S hS (dm_over X hDM)) hsep

/-- Finiteness of the diagonal implies the chart criterion for an affine diagonal. -/
theorem affine_of_finite
    (h : RelativeProperty B S hS (Space.finiteMorphismProperty B S hS)
      (Stack.diagonal.{0,0,1} B S hS X.val)) :
    Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X.val) := by
  intro U y hy F hF he
  let G := (spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj ⟨F, hF⟩
  exact ((Space.isFinite_iff_isAffineHom_and_isProper B S hS G.property
    (isAlgebraicSpace_yoneda B S hS U) (algebraicSpaceMap B S hS U G).hom).mp
    (h U y hy F hF he)).1

/-- Affineness in the form needed by the scheme-model construction. -/
theorem affine_diagonal (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val)
    (hsep : IsSeparatedOver B S hS X) :
    Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X.val) :=
  affine_of_finite X (finite_diagonal X hDM hsep)

/-- The same conclusion for absolute separatedness. -/
theorem affine_diagonal_absolute (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val)
    (hsep : AlgebraicStacks.IsAbsolutelySeparated B S hS B.contains_terminal X) :
    Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X.val) :=
  affine_diagonal X hDM
    (AlgebraicStacks.isSeparatedOver_of_isAbsolutelySeparated B S hS B.contains_terminal X hsep)

end StackMHS.Descent.AtlasRelation
