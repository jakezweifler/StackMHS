module

public import StacksFrontier.AlgebraicGeometry.Spaces.AffineOverSchemeRepresentable
public import StacksFrontier.AlgebraicGeometry.Stacks.AffineMorphism
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.DiagonalCriteriaDiagonalToProducts

/-!
# Scheme fibres of an affine diagonal

The affine diagonal of an algebraic stack, pulled back along any
scheme point of the product, is represented by an affine scheme
morphism to that test scheme. Apply Stacks 0CHQ over the smaller
base and then transport the representation to the original site
using 04SG. The test scheme need not be affine.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.PresheafOfCategories AlgebraicGeometry
open AlgebraicGeometry.Stack

universe w

namespace StackMHS.Descent.AtlasRelation

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}

/-- A scheme point of the product of stacks gives an affine fibre
of the diagonal, viewed over the original base. -/
theorem affine_fibre (T : BigFppfOver B S hS)
    (y : BigFppfOver B T.left.obj T.left.property ⥤ (CatFiberedInGroupoids.product X X).val.obj)
    (hy : y ⋙ (CatFiberedInGroupoids.product X X).val.p = Over.map T.hom)
    (hX : IsAlgebraicStack.{0,w} B S hS X.val)
    (hΔ : Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X)) :
    ∃ (R : BigFppfOver B S hS) (p : R ⟶ T),
      AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map p) ∧
      Nonempty (StacksRepresentableCFG.EquivalenceOver
        (TwoFibreProductOver.structureFunctor (Over.map T.hom) X.val.p
          (CatFiberedInGroupoids.product X X).val.p y (diagonalBasedFunctor B S hS X).toFunctor)
        (presheafOfCategories (yoneda.obj R ⋙ typeToCat)).p) := by
  have hdiag : Stack.IsRepresentableByAlgebraicSpaces B S hS (diagonalBasedFunctor B S hS X) :=
    hX.choose_spec.2.1
  obtain ⟨F, hF, ⟨e⟩⟩ := hdiag T y hy
  let G := (spacesOverSmallerBaseFunctor B T.left.obj S T.left.property hS T.hom).obj ⟨F, hF⟩
  have ha := hΔ T y hy F hF ⟨e⟩
  obtain ⟨R, p, ⟨i⟩, hp⟩ := Space.isAffineHom_representing_over_of_isAffineHom
    B S hS G.property (algebraicSpaceMap B S hS T G).hom ha
  let q := TwoFibreProductOver.fst (Over.map T.hom) X.val.p
    (CatFiberedInGroupoids.product X X).val.p y (diagonalBasedFunctor B S hS X).toFunctor
  let e' : StacksRepresentableCFG.EquivalenceOver q (discreteProjection F) := e
  let k := (e'.compRight (Over.map T.hom)).trans (relocalizeElementsEquivalenceOver T.hom F)
  let j := (spacesOverSmallerBaseFunctorForgetIso B T.left.obj S
    T.left.property hS T.hom).app ⟨F, hF⟩
  exact ⟨R, p, hp, ⟨StacksRepresentableCFG.EquivalenceOver.ofEq
    TwoFibreProductOver.fst_comp_eq (k.trans (equivalenceOverOfIso (j.symm ≪≫ i)))⟩⟩

end StackMHS.Descent.AtlasRelation
