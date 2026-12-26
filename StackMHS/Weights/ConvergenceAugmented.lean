module

public import StackMHS.Weights.ConvergenceCellSimplicialTop
public import StackMHS.Hodge.Augmented

/-!
# High weights of an augmented simplicial scheme

A rational descent comparison in degree n identifies the upper two grades
of the augmentation target with the equalizer of the face pullbacks in
that degree. The equalizer arrow is pullback along the original augmentation
at level zero. The geometric Hodge input is explicit as in Hodge.Augmented.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open OAI.NumberTheory.Transcendence StackMHS.Betti
open StackMHS.Descent.SimplicialCell StackMHS.Descent.SimplicialBetti
open scoped Simplicial

namespace StackMHS.Weights.SimplicialTower

open MHSCat

section Transfer

variable {C : Type*} [Category* C] {A B D E : C} {f g : B ⟶ D}
  {u : A ⟶ B} {hu : u ≫ f = u ≫ g}

/-- Change the point of an equalizer by an isomorphism. -/
def transferEqualizer (h : IsLimit (Fork.ofι u hu)) (e : E ≅ A) (v : E ⟶ B)
    (hv : v ≫ f = v ≫ g) (he : e.hom ≫ u = v) : IsLimit (Fork.ofι v hv) :=
  Fork.isLimitOfIsos _ h _ (Iso.refl _) (Iso.refl _) e.symm
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) (by
      change e.inv ≫ v = u ≫ 𝟙 _
      rw [← he, Iso.inv_hom_id_assoc, Category.comp_id])

end Transfer

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ)
  (X : SimplicialObject.Augmented (SchFT K)) (n : ℕ) (w : ℤ)

/-- Contravariant cohomology in one weight grade. -/
abbrev schemeGrade : (SchFT K)ᵒᵖ ⥤ MHSCat.{0} :=
  schemeFunctor s n ⋙ grWeight w

/-- Pullback from the target along the augmentation of the vertex scheme. -/
abbrev augmentationPull :=
  (schemeGrade s n w).map (X.hom.app (op ⦋0⦌)).op

/-- Agreement of the total comparison followed by restriction with ordinary
pullback from the augmentation target. This requires no descent hypothesis. -/
@[reassoc]
theorem augmentationMap_edge :
    (grWeight w).map (augmentationMap s n X) ≫ gradedEdge s X.left n w =
      augmentationPull s X n w := by
  let F := cellFunctor s n ⋙ grWeight w
  let l := stableLevel 0 n
  change F.map (augmentation X l).op ≫ F.map (incl X.left (Nat.zero_le l)).op ≫
    F.map (zeroIso X.left).hom.op =
      F.map (Cell.singleMap (X.hom.app (op ⦋0⦌))).op
  rw [← Category.assoc, ← F.map_comp, ← op_comp, incl_augmentation, ← F.map_comp,
    ← op_comp, zeroIso_augmentation]

theorem augmentationPull_condition :
    augmentationPull s X n w ≫ gradedFace s X.left n w 0 =
      augmentationPull s X n w ≫ gradedFace s X.left n w 1 := by
  let F := schemeGrade s n w
  have h (j : Fin 2) : X.left.δ j ≫ X.hom.app (op ⦋0⦌) = X.hom.app (op ⦋1⦌) :=
    (X.hom.naturality (SimplexCategory.δ j).op).trans (Category.comp_id _)
  change F.map _ ≫ F.map (X.left.δ (0 : Fin 2)).op =
    F.map _ ≫ F.map (X.left.δ (1 : Fin 2)).op
  rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, h, h]

variable (hw : 2 * (n : ℤ) - 1 ≤ w)
  (hd : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ n X))

/-- Rational descent in degree n gives the equalizer on its high grades. -/
def augmentationIsLimit :
    IsLimit (Fork.ofι (augmentationPull s X n w) (augmentationPull_condition s X n w)) :=
  transferEqualizer (gradedEdgeIsLimit s X.left n w hw)
    ((grWeight w).mapIso (descentIso s n X hd)) _ _ (augmentationMap_edge s X n w)

include hw hd in
/-- In particular, the pullback on each of the top two grades is injective. -/
theorem mono_augmentationPull : Mono (augmentationPull s X n w) :=
  mono_of_isLimit_fork (augmentationIsLimit s X n w hw hd)

/-- For split augmented schemes no descent input is needed. -/
def splitAugmentationIsLimit (e : SimplicialObject.Augmented.ExtraDegeneracy X) :
    IsLimit (Fork.ofι (augmentationPull s X n w) (augmentationPull_condition s X n w)) :=
  augmentationIsLimit s X n w hw (splitEquivS (SFT.anFunctor (Sp.pt s)) ℚ n X e).bijective

end StackMHS.Weights.SimplicialTower
