module

public import StackMHS.Geometry.StackCategory
public import StackMHS.Descent.AtlasRelation
public import StackMHS.Descent.AtlasRelationDM
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactSmoothAffineChart
public import StacksFrontier.AlgebraicGeometry.Stacks.QuasiCompactQuasiSeparatedStack
public import StacksFrontier.AlgebraicGeometry.Stacks.PseudoCatenary
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsSurjective
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothFpqcLocalAtTarget

/-!
# A single SFT atlas from finite type

Over an affine scheme take the structure morphism of the algebraic stack
in the sense of Stacks. Quasi-compactness gives a single smooth affine
chart covering the stack. Local finite type of its source follows by
composition. The chart is thus separated and of finite type over the base.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack

universe w

namespace StackMHS.FiniteTypeAtlas

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    (X : AlgebraicStacks.{0,w} B S hS)

/-- Relative smoothness in the universe used in the self-intersection construction. -/
theorem smooth {U : BigFppfOver B S hS} (f : schemeStack.{0,w} B S hS U ⟶ X)
    (hf : Stack.IsRepresentableByAlgebraicSpaces B S hS f.hom.hom)
    (h : AlgebraicStacks.IsSmooth B S hS f) :
    HasRelativeProperty.{0,0,1,0} B S hS (Space.smoothMorphismProperty B S hS) f.hom hf := by
  let P : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type) := fun _ _ g => Space.IsSmooth B S hS g
  let _ : (spaceProperty B S hS P).IsStableUnderBaseChange :=
    Space.isSmooth_isStableUnderBaseChange B S hS
  let _ : (spaceProperty B S hS P).IsLocalAtTarget (Space.Topology.fpqc.precoverage.{0,0} B S hS) :=
    Space.smooth_isLocalAtTarget_fpqc B S hS
  let _ : (spaceProperty B S hS P).IsLocalAtTarget (Space.Topology.fppf.precoverage.{0,0} B S hS) :=
    MorphismProperty.IsLocalAtTarget.of_le (L := Space.Topology.fpqc.precoverage.{0,0} B S hS)
      (Space.fppfPrecoverage_le_fpqcPrecoverage B S hS)
  exact hasRelativeProperty_of_hasPropertyOnSomeSmoothDiagram.{0,0} B S hS P
    (Space.isSmoothLocalOnSourceAndTarget_smooth B S hS) f.hom hf h

/-- A smooth chart over a locally finite-type stack is locally of finite type. -/
theorem chart_lft (hX : AlgebraicStacks.IsLocallyOfFiniteType B S hS (structureMorphism B S hS X))
    {U : BigFppfOver B S hS} (f : schemeStack.{0,w} B S hS U ⟶ X)
    (hf : AlgebraicStacks.IsSmooth B S hS f) : LocallyOfFiniteType (B.inclusion.map U.hom) := by
  obtain ⟨g, hg⟩ := exists_schemeMap_locallyOfFiniteType_of_schemeStackHom B S hS
    (f ≫ structureMorphism B S hS X)
    (AlgebraicStacks.isLocallyOfFiniteType_comp B S hS _ _
      (AlgebraicStacks.isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS
        (AlgebraicStacks.isLocallyOfFinitePresentation_of_isSmooth B S hS f hf)) hX)
  have he : g.left = U.hom := by simpa using Over.w g
  rw [← he]
  exact hg

variable [IsAffine S]

/-- A condition on the structure morphism, with no assumption on the diagonal. -/
theorem compact (hX : AlgebraicStacks.IsFiniteType B S hS (structureMorphism B S hS X)) :
    IsQuasiCompactStack.{0,w} B S hS X.val X.property :=
  isQuasiCompactStack_of_isQuasiCompactMorphism B S hS (structureMorphism B S hS X)
    hX.2 (isQuasiCompactStack_schemeStack_of_compactSpace B S hS _
      (inferInstanceAs (CompactSpace S)))

/-- Extract the scheme atlas and the precise relative properties used by 04T5. -/
theorem exists_sft (hX : AlgebraicStacks.IsFiniteType B S hS (structureMorphism B S hS X)) :
    ∃ (U : Over S) (hU : B.Contains U.left)
      (f : schemeFibredCategory B S hS (Space.schemeSiteObject B hS hU) ⟶ X.val)
      (hf : Stack.IsRepresentableByAlgebraicSpaces B S hS f.hom),
      IsSFT U.hom ∧ IsAffine U.left ∧
      HasRelativeProperty.{0,0,1,0} B S hS (Space.smoothMorphismProperty B S hS) f hf ∧
      HasRelativeProperty.{0,0,1,0} B S hS (Space.surjectiveMorphismProperty B S hS) f hf := by
  obtain ⟨W, f, ha, hsm, hsur, hf⟩ :=
    exists_affine_smooth_surjective_of_isQuasiCompactStack B S hS X (compact X hX)
  let U : Over S := Over.mk (B.inclusion.map W.hom)
  have : IsAffine U.left := ha
  have : LocallyOfFiniteType U.hom := chart_lft X hX.1 f hsm
  exact ⟨U, W.left.property, f.hom, hf, {}, ha, smooth X f hf hsm,
    (pointsMap_surjective_iff_isRelativelySurjective.{0,w,0} B S hS f hf).mp hsur⟩

/-- Finite type and affine diagonal suffice for an SFT scheme model. -/
theorem nonempty_model (hX : AlgebraicStacks.IsFiniteType B S hS (structureMorphism B S hS X))
    (hΔ : Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X.val)) :
    Nonempty (SchemeModel X.val) := by
  obtain ⟨U, hU, f, hf, hsft, _, hsm, hsur⟩ := exists_sft X hX
  exact Descent.AtlasRelation.nonempty_model X.property hU f hf hsm hsur hΔ

/-- The stack itself with the existence proof, needing no choice of atlas. -/
def ofAffineDiagonal (hX : AlgebraicStacks.IsFiniteType B S hS (structureMorphism B S hS X))
    (hΔ : Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X.val)) :
    SFTStack.{w} B S hS := ⟨X.val, X.property, nonempty_model X hX hΔ⟩

/-- In particular every separated finite-type DM stack over an affine base
has such a model. The DM hypothesis uses the Stacks atlas definition. -/
def ofDM (hX : AlgebraicStacks.IsFiniteType B S hS (structureMorphism B S hS X))
    (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val) (hsep : IsSeparatedOver B S hS X) :
    SFTStack.{w} B S hS :=
  ofAffineDiagonal X hX (Descent.AtlasRelation.affine_diagonal X hDM hsep)

end StackMHS.FiniteTypeAtlas
