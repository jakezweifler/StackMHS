module

public import StackMHS.Descent.AtlasRelationBase

/-!
# Scheme presentations of binary 2-fibre products

Apply Stacks 02XE to the diagonal fibre over U × V. The equivalence
is over the original site, so the representing scheme also represents
the required 2-fibre product of categories over the site. This is the
affine-diagonal version of the argument of Stacks 045G (1) ⇒ (4).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.PresheafOfCategories CategoryTheory.Limits
open CategoryTheory.TwoFibreProductOver
open AlgebraicGeometry AlgebraicGeometry.Stack

universe w

namespace StackMHS.Descent.AtlasRelation

attribute [local instance] Stack.hasBinaryProducts_bigFppfOver

variable {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    {X : CatFiberedInGroupoids.{0,0,1,1} (BigFppfOver B S hS)}
    (U V : BigFppfOver B S hS)
    (x : Over U ⥤ X.val.obj) (y : Over V ⥤ X.val.obj)
    (hx : x ⋙ X.val.p = Over.forget U) (hy : y ⋙ X.val.p = Over.forget V)

local notation "Z" => U ⨯ V
local notation "δ" => DiagonalFibre.Diag (BasedCategory.p (Subtype.val X))
local notation "P" => DiagonalFibre.ProdP (BasedCategory.p (Subtype.val X))
local notation "W" =>
  structureFunctor (Over.forget U) (Over.forget V) (𝟭 _) (Over.forget U) (Over.forget V)

/-- The pair of the two scheme-valued points over the product. -/
abbrev pair : BigFppfOver B (Z).left.obj (Z).left.property ⥤
    DiagonalFibre.Prod' X.val.p :=
  (Over.iteratedSliceBackward (U ⨯ V) ⋙ sliceProd U V) ⋙ prodMap x y hx hy

theorem pair_base : pair U V x y hx hy ⋙ P = Over.map (Z).hom := rfl

private theorem product_fibered : (W).IsFiberedInGroupoids :=
  TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _
    (Functor.IsFiberedInGroupoids.over_forget U) (Functor.IsFiberedInGroupoids.over_forget V)
    Functor.isFiberedInGroupoids_id rfl rfl

/-- The diagonal fibre and the 2-fibre product are equivalent over the site. -/
theorem comparison :
    Nonempty (StacksRepresentableCFG.EquivalenceOver
      (structureFunctor (Over.map (Z).hom) X.val.p P (pair U V x y hx hy) δ)
      (structureFunctor (Over.forget U) (Over.forget V) X.val.p x y)) := by
  let t := Over.iteratedSliceBackward (U ⨯ V) ⋙ sliceProd U V
  have ht : t.IsEquivalence :=
    ((Over.iteratedSliceEquiv (U ⨯ V)).symm.trans
      (sliceProd U V).asEquivalence).isEquivalence_functor
  let j := precomposeFst (Over.map (Z).hom) W X.val.p P (prodMap x y hx hy) δ t rfl
  have hj : j.IsEquivalence :=
    isEquivalence_precomposeFst (Over.map (Z).hom) W X.val.p P (prodMap x y hx hy) δ t rfl
      X.property (Functor.IsFiberedInGroupoids.over_map (Z).hom) (product_fibered U V) ht rfl
  refine StacksRepresentableCFG.nonempty_equivalenceOver_of_isEquivalence ?_ ?_
    (j ⋙ prodDiagComparison x y hx hy) rfl ?_
  · exact TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _
      (Functor.IsFiberedInGroupoids.over_map (Z).hom) X.property
      (CatFiberedInGroupoids.product X X).property (pair_base U V x y hx hy) rfl
  · exact TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _
      (Functor.IsFiberedInGroupoids.over_forget U) (Functor.IsFiberedInGroupoids.over_forget V)
      X.property hx hy
  · exact (j.asEquivalence.trans
      (prodDiagComparison x y hx hy).asEquivalence).isEquivalence_functor

include hx hy in
/-- Two scheme points of a stack with affine diagonal have a scheme-valued
2-fibre product carrying an affine map to the scheme product. -/
theorem exists_product (hX : IsAlgebraicStack.{0,w} B S hS X.val)
    (hΔ : Stack.IsAffineHom B S hS (Stack.diagonal.{0,0,1} B S hS X)) :
    ∃ (R : BigFppfOver B S hS) (p : R ⟶ U ⨯ V),
      AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map p) ∧
      Nonempty (StacksRepresentableCFG.EquivalenceOver
        (structureFunctor (Over.forget U) (Over.forget V) X.val.p x y)
        (presheafOfCategories (yoneda.obj R ⋙ typeToCat)).p) := by
  obtain ⟨R, p, hp, ⟨e⟩⟩ := affine_fibre (U ⨯ V) (pair U V x y hx hy)
    (pair_base U V x y hx hy) hX hΔ
  obtain ⟨k⟩ := comparison U V x y hx hy
  exact ⟨R, p, hp, ⟨k.symm.trans e⟩⟩

end StackMHS.Descent.AtlasRelation
