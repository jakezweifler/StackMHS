import StackMHS.Descent.AtlasExistence

open CategoryTheory Limits Opposite AlgebraicGeometry Stacks.Groupoids
open StackMHS.Descent
open StackMHS.Descent.AtlasPoints

#check @embedding
#check @exists_arrow
#check @Link
#check @Link.fullyFaithful
#check @Link.comparison
#check @StackMHS.Descent.AtlasPoints.Square.twoIso

#print axioms points_map
#print axioms StackMHS.Descent.AtlasPoints.source
#print axioms StackMHS.Descent.AtlasPoints.target
#print axioms StackMHS.Descent.AtlasPoints.compose
#print axioms fullyFaithful
#print axioms embedding_over
#print axioms pt_base
#print axioms arrow_source
#print axioms arrow_target
#print axioms arrow_comp
#print axioms lift_iff
#print axioms exists_arrow
#print axioms fibered
#print axioms res_cartesian
#print axioms vert_res
#print axioms Link.component_fac
#print axioms Link.component_natural
#print axioms Link.image_natural
#print axioms Link.image_injective
#print axioms Link.image_surjective
#print axioms Link.image_comp
#print axioms Link.image_id
#print axioms Link.map_identity
#print axioms Link.map_comp
#print axioms Link.hom
#print axioms Link.uniqueLiftAt_site
#print axioms Link.fullyFaithful
#print axioms Link.secondFullyFaithful
#print axioms Link.second_smooth
#print axioms Link.second_surjective
#print axioms Link.bijective_second
#print axioms Link.comparison
#print axioms Link.comparison_spec
#print axioms Link.square
#print axioms StackMHS.Descent.AtlasPoints.Square.precomp
#print axioms StackMHS.Descent.AtlasPoints.Square.symm
#print axioms StackMHS.Descent.AtlasPoints.Square.trans
#print axioms StackMHS.Descent.AtlasPoints.Square.twoIso

#check @Link.modelIso_eq
#check @Link.modelIso_trans
#print axioms Link.modelIso_span
#print axioms Link.modelIso_spec
#print axioms Link.modelIso_eq
#print axioms Link.modelIso_trans_spec
#print axioms Link.modelIso_trans
#print axioms Link.modelIso_self
#print axioms Link.modelIso_symm

#check @AtlasSpace.represented
#print axioms AtlasSpace.cartesian
#print axioms AtlasSpace.represented
#print axioms AtlasSpace.fst_smooth
#print axioms AtlasSpace.fst_surjective
#print axioms AtlasSpace.snd_smooth
#print axioms AtlasSpace.snd_surjective

#check @AtlasSpace.exists_link
#check @AtlasSpace.exists_sft_link
#print axioms AtlasSpace.yoneda_cover
#print axioms AtlasSpace.cover_smooth
#print axioms AtlasSpace.cover_surjective
#print axioms AtlasSpace.object_eq
#print axioms AtlasSpace.pt_eq
#print axioms AtlasSpace.exists_iso
#print axioms AtlasSpace.nonempty_link
#print axioms AtlasSpace.exists_link
#print axioms StackMHS.AtlasShrink.exists_sft
#print axioms AtlasSpace.exists_sft_link
