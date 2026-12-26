module

public import StackMHS.Hodge.SimplicialPair
public import StackMHS.Hodge.Augmented
public import StackMHS.Hodge.Relative

/-!
# Relative descent for augmented simplicial schemes

The comparison from relative singular cohomology of a pair to cohomology
of an augmented resolution of the pair is natural for commutative squares.
It is invertible whenever the two augmentations induce isomorphisms in
the adjacent absolute degrees. In particular this applies to split resolutions.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry OAI.NumberTheory.Transcendence
open StackMHS.Descent.SimplicialCell

namespace StackMHS.Betti.SimplicialPair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ) {n : ℕ}

abbrev Augmented (K : Type) [Field K] :=
  Arrow (SimplicialObject.Augmented (SchFT K))

abbrev drop (K : Type) [Field K] : Augmented K ⥤ Pair K :=
  SimplicialObject.Augmented.drop.mapArrow

abbrev point (K : Type) [Field K] : Augmented K ⥤ Arrow (SchFT K) :=
  SimplicialObject.Augmented.point.mapArrow

abbrev single (K : Type) [Field K] := (Cell.singleFunctor (SchFT K)).mapArrow

/-- The single-cell relative realization is the actual singular mapping fiber. -/
def singlePairIso : (single K).op ⋙ Cone.cohomology s i ≅ relativeFunctor s i :=
  NatIso.ofComponents (fun X => pairIso s i X.unop.hom) (fun f =>
    MHSCat.hom_ext (LinearMap.ext (Cell.pairB_pullB (Sp.pt s) ℚ i _ _
      f.unop.left f.unop.right f.unop.w)))

/-- At each cutoff, augment simultaneously on source and target. -/
def augment (n : ℕ) : drop K ⋙ truncate K n ⟶ point K ⋙ single K where
  app X := Arrow.homMk' (augmentation X.left n) (augmentation X.right n)
    (augmentation_natural n X.hom).symm
  naturality _ _ f := Arrow.hom_ext _ _ (augmentation_natural n f.left)
    (augmentation_natural n f.right)

def augmentPull :
    (point K).op ⋙ (single K).op ⋙ Cone.cohomology s i ⟶ (drop K).op ⋙ cohomology s i where
  app X := (Cone.cohomology s i).map ((augment (stableLevel 0 i)).app X.unop).op
  naturality _ _ f := FiniteDescent.pull_square (Cone.cohomology s i)
    ((augment (stableLevel 0 i)).naturality f.unop).symm

/-- The comparison from the cohomology of the augmented pair to the
cohomology of the simplicial pair. -/
def comparison : (point K).op ⋙ relativeFunctor s i ⟶ (drop K).op ⋙ cohomology s i :=
  Functor.whiskerLeft (point K).op (singlePairIso s i).inv ≫ augmentPull s i

theorem augmentation_isIso (X : SimplicialObject.Augmented (SchFT K))
    (h : IsIso (augmentationMap s i X)) (hn : i < (n : ℤ)) :
    IsIso ((cellFunctor s i).map (augmentation X n).op) := by
  let k : stableLevel 0 i ≤ n := stableLevel_le.mpr (by omega)
  have a := incl_isIso s i X.left k (stable i)
  have w : (cellFunctor s i).map (augmentation X n).op ≫
      (cellFunctor s i).map (incl X.left k).op = augmentationMap s i X := by
    rw [← Functor.map_comp, ← op_comp, incl_augmentation]
    rfl
  exact @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ a h w

theorem comparison_isIso (X : Augmented K)
    (t₁ : IsIso (augmentationMap s (i-1) X.right))
    (s₁ : IsIso (augmentationMap s (i-1) X.left))
    (t₀ : IsIso (augmentationMap s i X.right))
    (s₀ : IsIso (augmentationMap s i X.left)) :
    IsIso ((comparison s i).app (op X)) := by
  have h₀ := stable i
  have h₁ : i - 1 < (stableLevel 0 i : ℤ) := by omega
  have h : IsIso ((augmentPull s i).app (op X)) :=
    Cone.isIso s i ((augment (stableLevel 0 i)).app X)
      (augmentation_isIso s (i-1) X.right t₁ h₁) (augmentation_isIso s (i-1) X.left s₁ h₁)
      (augmentation_isIso s i X.right t₀ h₀) (augmentation_isIso s i X.left s₀ h₀)
  change IsIso ((singlePairIso s i).inv.app (op ((point K).obj X)) ≫
    (augmentPull s i).app (op X))
  infer_instance

/-- Split resolutions compare with the genuine singular cohomology of pairs. -/
def splitIso (X : Augmented K)
    (u : SimplicialObject.Augmented.ExtraDegeneracy X.left)
    (v : SimplicialObject.Augmented.ExtraDegeneracy X.right) :
    (relativeFunctor s i).obj (op ((point K).obj X)) ≅
      (cohomology s i).obj (op ((drop K).obj X)) :=
  letI := comparison_isIso s i X
    (splitDescentIso s (i-1) X.right v).isIso_hom (splitDescentIso s (i-1) X.left u).isIso_hom
    (splitDescentIso s i X.right v).isIso_hom (splitDescentIso s i X.left u).isIso_hom
  asIso ((comparison s i).app (op X))

@[reassoc] theorem splitIso_natural {X Y : Augmented K} (f : X ⟶ Y)
    (ux : SimplicialObject.Augmented.ExtraDegeneracy X.left)
    (vx : SimplicialObject.Augmented.ExtraDegeneracy X.right)
    (uy : SimplicialObject.Augmented.ExtraDegeneracy Y.left)
    (vy : SimplicialObject.Augmented.ExtraDegeneracy Y.right) :
    (splitIso s i Y uy vy).hom ≫ (cohomology s i).map ((drop K).map f).op =
      (relativeFunctor s i).map ((point K).map f).op ≫ (splitIso s i X ux vx).hom :=
  ((comparison s i).naturality f.op).symm

end StackMHS.Betti.SimplicialPair
