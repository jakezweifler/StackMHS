module

public import StackMHS.Hodge.SimplicialPair
public import StackMHS.Hodge.LongExact

/-!
# The long exact sequence of a simplicial pair

Use the relative cone sequence at the cutoff for degree j = i+1.
In degree i, the absolute terms at this cutoff identify naturally with
the stable groups. Consequently the connecting homomorphism is natural
for maps of pairs despite the change of truncation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Descent.SimplicialCell

namespace StackMHS.Betti.SimplicialPair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {j : ℤ}

abbrev source := (Arrow.leftFunc : Pair K ⥤ _).op ⋙ simplicialFunctor s i
abbrev target := (Arrow.rightFunc : Pair K ⥤ _).op ⋙ simplicialFunctor s i

/-- The map to ordinary cohomology of the target of the arrow. -/
def projection : cohomology s i ⟶ target s i :=
  Functor.whiskerLeft (truncate K (stableLevel 0 i)).op (Cone.projection s i)

/-- Ordinary pullback along the simplicial map. -/
def restriction : target s i ⟶ source s i :=
  Functor.whiskerLeft (truncate K (stableLevel 0 i)).op (Cone.pullback s i)

@[simp] theorem restriction_app (X : Pair K) :
    (restriction s i).app (op X) = (simplicialFunctor s i).map X.hom.op := rfl

/-- Compare the stable group of degree i with the cutoff for degree j. -/
def adjacent (e : i + 1 = j) :
    simplicialFunctor s i ≅ truncatedFunctor s i (stableLevel 0 j) :=
  (truncationIso s i (by have := stable j; omega)).symm

/-- The connecting map, with the cochain sign supplied by `cellDelta`. -/
def connecting (e : i + 1 = j) : source s i ⟶ cohomology s j where
  app X := (adjacent s i e).hom.app (op X.unop.left) ≫
    (Cone.connecting s i e).app (op ((truncate K (stableLevel 0 j)).obj X.unop))
  naturality X Y f := by
    let F := truncate K (stableLevel 0 j)
    let p := adjacent s i e
    let q := Cone.connecting s i e
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ q.app (op (F.obj Y.unop))) (p.hom.naturality f.unop.left.op)).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (p.hom.app (op X.unop.left) ≫ ·)
            (q.naturality (F.map f.unop).op)).trans (Category.assoc _ _ _).symm)))

variable (X : Pair K)

theorem exact_left (e : i + 1 = j) :
    Function.Exact (MHSCat.hom ((connecting s i e).app (op X))).toLinearMap
      (MHSCat.hom ((projection s j).app (op X))).toLinearMap := by
  let Y := (truncate K (stableLevel 0 j)).obj X
  exact MHSCat.exact_of_iso _ _ ((Cone.connecting s i e).app (op Y))
    ((Cone.projection s j).app (op Y)) ((adjacent s i e).app (op X.left))
    (Iso.refl _) (Iso.refl _) (Category.comp_id _) ((Category.comp_id _).trans
      (Category.id_comp _).symm) (exact_delta_pull s Y.hom i e)

theorem exact_right (e : i + 1 = j) :
    Function.Exact (MHSCat.hom ((restriction s i).app (op X))).toLinearMap
      (MHSCat.hom ((connecting s i e).app (op X))).toLinearMap := by
  let Y := (truncate K (stableLevel 0 j)).obj X
  exact MHSCat.exact_of_iso _ _ ((Cone.pullback s i).app (op Y))
    ((Cone.connecting s i e).app (op Y)) ((adjacent s i e).app (op X.right))
    ((adjacent s i e).app (op X.left)) (Iso.refl _)
    ((adjacent s i e).hom.naturality X.hom.op) (Category.comp_id _)
    (exact_pull_delta s Y.hom i e)

/-- Relative long exact sequence of the stable MHS groups. -/
theorem longExact :
    MHSCat.LongExact (fun i => (projection s i).app (op X))
      (fun i => (simplicialFunctor s i).map X.hom.op)
      (fun {_ _} e => (connecting s _ e).app (op X)) where
  left {i _j} e := exact_left s i X e
  mid i := exact_pull_pull s ((truncate K (stableLevel 0 i)).obj X).hom i
  right {i _j} e := exact_right s i X e

end StackMHS.Betti.SimplicialPair
