import StackMHS.Descent.AtlasRelation
import StackMHS.Descent.AtlasRelationDM

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Stack
open StackMHS StackMHS.Descent

#check @AtlasRelation.affine_fibre
#check @AtlasRelation.exists_product
#check @AtlasRelation.exists_sft
#check @AtlasRelation.nonempty_model
#check @AtlasRelation.finite_diagonal
#check @AtlasRelation.affine_diagonal

#print axioms AtlasRelation.affine_fibre
#print axioms AtlasRelation.pair_base
#print axioms AtlasRelation.comparison
#print axioms AtlasRelation.exists_product
#print axioms AtlasRelation.product_sft
#print axioms AtlasRelation.relation_lft
#print axioms AtlasRelation.exists_sft
#print axioms AtlasRelation.nonempty_model
#print axioms AtlasRelation.finite_diagonal_quasiDM
#print axioms AtlasRelation.dm_over
#print axioms AtlasRelation.finite_diagonal
#print axioms AtlasRelation.affine_of_finite
#print axioms AtlasRelation.affine_diagonal
#print axioms AtlasRelation.affine_diagonal_absolute

universe w

-- Any SFT smooth presentation of a separated DM stack has SFT arrows.
example {B : BigFppfSite.{0}} {S : Scheme.{0}} {hS : B.Contains S}
    (X : AlgebraicStacks.{0,w} B S hS)
    (hDM : IsDeligneMumfordStack.{0,w} B S hS X.val.val) (hsep : IsSeparatedOver B S hS X)
    {U : Over S} [IsSFT U.hom] (hU : B.Contains U.left)
    (f : schemeFibredCategory B S hS (Space.schemeSiteObject B hS hU) ⟶ X.val)
    (hf : Stack.IsRepresentableByAlgebraicSpaces B S hS f.hom)
    (hsm : HasRelativeProperty.{0,0,1,0} B S hS (Space.smoothMorphismProperty B S hS) f hf) :
    ∃ (R : Over S) (hR : B.Contains R.left),
      IsSFT R.hom ∧ Nonempty (SchemeModel.RepresentsRelation hU hR f) :=
  AtlasRelation.exists_sft X.property hU f hf hsm (AtlasRelation.affine_diagonal X hDM hsep)
