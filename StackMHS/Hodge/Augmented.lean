module

public import StackMHS.Hodge.Simplicial
public import StackMHS.Descent.Split

/-!
# Augmented simplicial schemes in mixed Hodge structures

The geometric augmentation is a map of mixed Hodge structures. Its being
an isomorphism reduces to ordinary singular cohomological descent. This
applies to split augmented objects by the extra-degeneracy contraction.
It also reduces compatibility under a refinement to a commutative square
of actual morphisms of mixed Hodge structures.

The comparison of filtrations uses `Geo.Mixed` as in `Hodge.Cell`.
-/

set_option linter.concreteInstances false

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell StackMHS.Descent.SimplicialBetti

namespace StackMHS.Betti

variable {K : Type} [Field K] [Geo.Mixed] (s : K →+* ℂ) (i : ℤ)

theorem simplicialPull_homotopy {A B : SimplicialObject (SchFT K)} {f g : A ⟶ B}
    (H : SimplicialObject.Homotopy f g) :
    simplicialPull s i f = simplicialPull s i g :=
  MHS.Hom.ext (pullS_homotopy (SFT.anFunctor (Sp.pt s)) ℚ i H)

variable (X : SimplicialObject.Augmented (SchFT K))

/-- Pullback along the augmentation, with the single-object cell on the source. -/
def augmentationMap :
    (schemeFunctor s i).obj (op X.right) ⟶ (simplicialFunctor s i).obj (op X.left) :=
  MHSCat.ofHom (cellPull s i (augmentation X (stableLevel 0 i)))

/-- Under the one-cell comparison, this induces the usual singular map. -/
theorem augmentationMap_comp_single :
    (MHSCat.hom (augmentationMap s i X)).toLinearMap ∘ₗ
        (Cell.singleB (Sp.pt s) ℚ i X.right).symm.toLinearMap =
      comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X := rfl

theorem augmentationMap_natural {X Y : SimplicialObject.Augmented (SchFT K)} (f : X ⟶ Y) :
    augmentationMap s i Y ≫ (simplicialFunctor s i).map f.left.op =
      (schemeFunctor s i).map f.right.op ≫ augmentationMap s i X := by
  apply MHSCat.hom_ext
  let F := SFT.anFunctor (Sp.pt s)
  let n := stableLevel 0 i
  exact (Cell.pullS_comp F ℚ i (map n f.left) (augmentation Y n)).symm.trans <|
    (congrArg (Cell.pullS F ℚ i) (augmentation_natural n f)).trans <|
      Cell.pullS_comp F ℚ i (augmentation X n) (Cell.singleMap f.right)

theorem augmentationMap_isIso_iff :
    IsIso (augmentationMap s i X) ↔
      Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X) :=
  (MHSCat.isIso_iff_bijective _).trans
    (Function.Bijective.of_comp_iff _
      (Cell.singleB (Sp.pt s) ℚ i X.right).symm.bijective).symm

/-- Upgrade any proof of singular descent along the given augmentation. -/
def descentIso (h : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X)) :
    (schemeFunctor s i).obj (op X.right) ≅ (simplicialFunctor s i).obj (op X.left) := by
  have := (augmentationMap_isIso_iff s i X).mpr h
  exact asIso (augmentationMap s i X)

@[simp] theorem descentIso_hom (h) :
    (descentIso s i X h).hom = augmentationMap s i X := rfl

/-- A splitting in the category of schemes gives descent with no further
topological or cohomological hypotheses. -/
def splitDescentIso (ed : SimplicialObject.Augmented.ExtraDegeneracy X) :
    (schemeFunctor s i).obj (op X.right) ≅ (simplicialFunctor s i).obj (op X.left) :=
  descentIso s i X (splitEquivS (SFT.anFunctor (Sp.pt s)) ℚ i X ed).bijective

theorem splitDescentIso_natural {X Y : SimplicialObject.Augmented (SchFT K)}
    (f : X ⟶ Y) (eX : SimplicialObject.Augmented.ExtraDegeneracy X)
    (eY : SimplicialObject.Augmented.ExtraDegeneracy Y) :
    (splitDescentIso s i Y eY).hom ≫ (simplicialFunctor s i).map f.left.op =
      (schemeFunctor s i).map f.right.op ≫ (splitDescentIso s i X eX).hom :=
  augmentationMap_natural s i f

/-- Independence of the chosen contraction, including the inverse map. -/
theorem splitDescentIso_eq (a b : SimplicialObject.Augmented.ExtraDegeneracy X) :
    splitDescentIso s i X a = splitDescentIso s i X b :=
  congrArg (descentIso s i X) (Subsingleton.elim _ _)

/-- Rational descent on both sides of an augmented map ensures that
refinement induces an MHS isomorphism if the base map is an isomorphism. -/
theorem refinement_isIso {X Y : SimplicialObject.Augmented (SchFT K)}
    (f : X ⟶ Y) [IsIso f.right]
    (hX : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i X))
    (hY : Function.Bijective (comparisonS (SFT.anFunctor (Sp.pt s)) ℚ i Y)) :
    IsIso ((simplicialFunctor s i).map f.left.op) := by
  have := (augmentationMap_isIso_iff s i X).mpr hX
  have := (augmentationMap_isIso_iff s i Y).mpr hY
  have h : IsIso (augmentationMap s i Y ≫ (simplicialFunctor s i).map f.left.op) := by
    rw [augmentationMap_natural]
    infer_instance
  exact IsIso.of_isIso_comp_left (augmentationMap s i Y) _

end StackMHS.Betti
