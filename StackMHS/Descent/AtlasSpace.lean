module

public import StacksFrontier.AlgebraicGeometry.Stacks.PresentationAtlasSmallUniverse
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertySpaceBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.BaseChangeRepresentableBySpace

/-!
# The common algebraic space of two Stacks presentations

The 2-fibre product of the atlases of two presentations of an
algebraic stack is represented by an algebraic space. Both projections
of this space are smooth and surjective, by Stacks 04X0 and 04XC.
No separatedness assumption on the diagonal enters this step.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Stack AlgebraicGeometry.Stack.GroupoidPresentation

universe w

namespace StackMHS.Descent.AtlasSpace

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (P Q : GroupoidPresentation B S hS X.val)

/-- The canonical square of the two atlases. -/
abbrev square : Bicategory.TwoCommSq (atlasMap P) (atlasMap Q) :=
  CatFiberedInGroupoids.twoFibreProductSquare.{0,0,1,1} (atlasMap P) (atlasMap Q)

def cartesian : Bicategory.IsTwoFibreProduct (square P Q) :=
  CatFiberedInGroupoids.isTwoFibreProduct_twoFibreProductSquare.{0,0,1,1}
    (atlasMap P) (atlasMap Q)

theorem represented (hX : IsAlgebraicStack.{0,w} B S hS X.val) :
    Stack.IsRepresentableByAlgebraicSpace B S hS (square P Q).pt :=
  isRepresentableByAlgebraicSpace_twoFibreProduct B S hS X (objectStack P) (objectStack Q)
    (atlasMap P).hom (atlasMap Q).hom (isRepresentableByAlgebraicSpaces_atlasMap Q hX)
    ⟨P.groupoid.objects.obj, P.groupoid.objects.property,
      ⟨StacksRepresentableCFG.EquivalenceOver.refl _⟩⟩

variable {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type}
    (e : StacksRepresentableCFG.EquivalenceOver (square P Q).pt.val.p
      (presheafOfCategories (F ⋙ typeToCat)).p)

/-- The first projection, on the representing presheaves. -/
def fst : F ⟶ P.groupoid.objects.obj :=
  representingMap B S hS (square P Q).pt (objectStack P) F P.groupoid.objects.obj
    e (StacksRepresentableCFG.EquivalenceOver.refl _) (square P Q).fst

/-- The second projection, on the representing presheaves. -/
def snd : F ⟶ Q.groupoid.objects.obj :=
  representingMap B S hS (square P Q).pt (objectStack Q) F Q.groupoid.objects.obj
    e (StacksRepresentableCFG.EquivalenceOver.refl _) (square P Q).snd

theorem fst_smooth (hX : IsAlgebraicStack.{0,w} B S hS X.val) (hF : IsAlgebraicSpace B S hS F) :
    Space.IsSmooth B S hS (fst P Q e) :=
  prop_representingMap_of_hasRelativeProperty.{0,0} B S hS
    (Space.smoothMorphismProperty B S hS) (atlasMap Q)
    (isRepresentableByAlgebraicSpaces_atlasMap Q hX)
    (isRelativelySmooth_atlasMap Q hX).2 (objectStack P) (atlasMap P)
    (square P Q) (cartesian P Q) F P.groupoid.objects.obj hF P.groupoid.objects.property
    e (StacksRepresentableCFG.EquivalenceOver.refl _)

theorem fst_surjective (hX : IsAlgebraicStack.{0,w} B S hS X.val) (hF : IsAlgebraicSpace B S hS F) :
    Space.IsSurjective B S hS (fst P Q e) :=
  prop_representingMap_of_hasRelativeProperty.{0,0} B S hS
    (Space.surjectiveMorphismProperty B S hS) (atlasMap Q)
    (isRepresentableByAlgebraicSpaces_atlasMap Q hX)
    (isRelativelySurjective_atlasMap Q hX) (objectStack P) (atlasMap P)
    (square P Q) (cartesian P Q) F P.groupoid.objects.obj hF P.groupoid.objects.property
    e (StacksRepresentableCFG.EquivalenceOver.refl _)

theorem snd_smooth (hX : IsAlgebraicStack.{0,w} B S hS X.val) (hF : IsAlgebraicSpace B S hS F) :
    Space.IsSmooth B S hS (snd P Q e) :=
  prop_representingMap_of_hasRelativeProperty.{0,0} B S hS
    (Space.smoothMorphismProperty B S hS) (atlasMap P)
    (isRepresentableByAlgebraicSpaces_atlasMap P hX)
    (isRelativelySmooth_atlasMap P hX).2 (objectStack Q) (atlasMap Q)
    (square P Q).swap (Bicategory.isTwoFibreProduct_swap (cartesian P Q))
    F Q.groupoid.objects.obj hF Q.groupoid.objects.property
    e (StacksRepresentableCFG.EquivalenceOver.refl _)

theorem snd_surjective (hX : IsAlgebraicStack.{0,w} B S hS X.val) (hF : IsAlgebraicSpace B S hS F) :
    Space.IsSurjective B S hS (snd P Q e) :=
  prop_representingMap_of_hasRelativeProperty.{0,0} B S hS
    (Space.surjectiveMorphismProperty B S hS) (atlasMap P)
    (isRepresentableByAlgebraicSpaces_atlasMap P hX)
    (isRelativelySurjective_atlasMap P hX) (objectStack Q) (atlasMap Q)
    (square P Q).swap (Bicategory.isTwoFibreProduct_swap (cartesian P Q)) F Q.groupoid.objects.obj hF Q.groupoid.objects.property
    e (StacksRepresentableCFG.EquivalenceOver.refl _)

end StackMHS.Descent.AtlasSpace
