module

public import StackMHS.Hodge.SimplicialPairDescent
public import StackMHS.Hodge.SimplicialPairExact

/-!
# Comparison of the relative sequences under augmentation

The absolute and relative maps from the augmented singular groups to
the simplicial groups intertwine both projection and the connecting map.
The latter uses compatibility of augmentation with the change of cutoff.
These identities hold for every augmented pair, without assuming descent.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell

namespace StackMHS.Betti.SimplicialPair

private theorem paste {A B C D E F : MHSCat.{0}} (u : A ≅ B) (v : C ≅ D)
    (m : A ⟶ E) (n : C ⟶ F) (p : A ⟶ C) (q : B ⟶ D) (r : E ⟶ F)
    (h : u.hom ≫ q = p ≫ v.hom) (k : m ≫ r = p ≫ n) :
    (u.inv ≫ m) ≫ r = q ≫ v.inv ≫ n := by
  apply (cancel_epi u.hom).mp
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, h,
    Category.assoc, Iso.hom_inv_id_assoc, k]

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {j : ℤ} (X : Augmented K)

@[reassoc] theorem comparison_projection :
    (comparison s i).app (op X) ≫ (projection s i).app (op ((drop K).obj X)) =
      MHSCat.ofHom (relativeProjection s i X.hom.right) ≫ (singleIso s i X.right.right).inv ≫
        augmentationMap s i X.right := by
  let Y := (point K).obj X
  exact paste (pairIso s i X.hom.right) (singleIso s i X.right.right)
    ((augmentPull s i).app (op X)) (augmentationMap s i X.right)
    ((Cone.projection s i).app (op ((single K).obj Y))) _ _
    (MHSCat.hom_ext (LinearMap.ext (Cell.πH_pairB (Sp.pt s) ℚ X.hom.right i)))
    ((Cone.projection s i).naturality ((augment (stableLevel 0 i)).app X).op)

/-- The longer truncation used in the connecting map receives the same
absolute comparison. -/
theorem augmentation_adjacent (Y : SimplicialObject.Augmented (SchFT K))
    (e : i + 1 = j) :
    augmentationMap s i Y ≫ (adjacent s i e).hom.app (op Y.left) =
      (cellFunctor s i).map (augmentation Y (stableLevel 0 j)).op := by
  have h := stable j
  let k : stableLevel 0 i ≤ stableLevel 0 j := stableLevel_le.mpr (by omega)
  let a := (adjacent s i e).app (op Y.left)
  have p : (cellFunctor s i).map (augmentation Y (stableLevel 0 j)).op ≫ a.inv =
      augmentationMap s i Y := by
    change (cellFunctor s i).map _ ≫ (cellFunctor s i).map (incl Y.left k).op = _
    rw [← Functor.map_comp, ← op_comp, incl_augmentation]
    rfl
  exact (congrArg (· ≫ a.hom) p.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg ((cellFunctor s i).map (augmentation Y (stableLevel 0 j)).op ≫ ·)
      a.inv_hom_id).trans (Category.comp_id _)))

theorem augmentPull_connecting (e : i + 1 = j) :
    augmentationMap s i X.left ≫ (connecting s i e).app (op ((drop K).obj X)) =
      (Cone.connecting s i e).app (op ((single K).obj ((point K).obj X))) ≫
        (augmentPull s j).app (op X) := by
  let w := (augment (stableLevel 0 j)).app X
  let d := (Cone.connecting s i e).app (op ((truncate K (stableLevel 0 j)).obj ((drop K).obj X)))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ d) (augmentation_adjacent s i X.left e)).trans
      ((Cone.connecting s i e).naturality w.op))

@[reassoc] theorem comparison_connecting (e : i + 1 = j) :
    ((singleIso s i X.left.right).inv ≫ augmentationMap s i X.left) ≫
        (connecting s i e).app (op ((drop K).obj X)) =
      MHSCat.ofHom (relativeDelta s i X.hom.right e) ≫ (comparison s j).app (op X) := by
  let Y := (point K).obj X
  exact paste (singleIso s i X.left.right) (pairIso s j X.hom.right)
    (augmentationMap s i X.left) ((augmentPull s j).app (op X))
    ((Cone.connecting s i e).app (op ((single K).obj Y))) _ _
    (MHSCat.hom_ext (LinearMap.ext fun x => (Cell.pairB_δB (Sp.pt s) ℚ X.hom.right e x).symm))
    (augmentPull_connecting s i X e)

end StackMHS.Betti.SimplicialPair
