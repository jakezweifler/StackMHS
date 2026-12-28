module

public import StackMHS.Duality.RelativeReynoldsVertex
public import StackMHS.Hodge.FiniteTransferRelative
public import StackMHS.Weights.FiniteTransferEdge

/-!
# The two absolute restrictions for the relative exact sequence

We need the absolute projector in integer degrees, including the term in
degree −1 preceding relative H⁰. Use the transfer computation of the
stable edge in each degree.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open StackMHS.Descent.SimplicialCell StackMHS.Betti.FiniteTransfer
open scoped Simplicial

namespace StackMHS.Betti.SimplicialPair

variable {K : Type} [Field K] (s : K →+* ℂ) (i : ℤ)
    {Y Z : SimplicialObject (SchFT K)} (hY : Cartesian Y) (hZ : Cartesian Z)

abbrev absFace (Y : SimplicialObject (SchFT K)) (j : Fin 2) :=
  MHSCat.ofHom (schemePull s i (Y.δ j))

def absTransfer (p : ℕ) :
    MHSCat.of (schemeMHS s i (Y _⦋p+1⦌)) ⟶ MHSCat.of (schemeMHS s i (Y _⦋p⦌)) :=
  have := hY.proper p
  have := hY.etale p
  MHSCat.ofHom (morphism s (Y.δ 0) i)

abbrev absProjector := absFace s i Y 1 ≫ absTransfer s i hY 0

theorem absTransfer_face (j : Fin 2) :
    absTransfer s i hY 0 ≫ absFace s i Y j =
      MHSCat.ofHom (schemePull s i (Y.δ j.succ)) ≫ absTransfer s i hY 1 := by
  have := hY.proper 0
  have := hY.etale 0
  have := hY.proper 1
  have := hY.etale 1
  exact (morphism_baseChange s _ i (hY.cartesian j)).symm

theorem absProjector_invariant :
    absProjector s i hY ≫ absFace s i Y 0 = absProjector s i hY ≫ absFace s i Y 1 := by
  have k : Y.δ (0 : Fin 2).succ ≫ Y.δ (1 : Fin 2) =
      Y.δ (1 : Fin 2).succ ≫ Y.δ (1 : Fin 2) :=
    (Y.δ_comp_δ (le_refl (1 : Fin 2))).symm
  have e : absFace s i Y 1 ≫ MHSCat.ofHom (schemePull s i (Y.δ (0 : Fin 2).succ)) =
      absFace s i Y 1 ≫ MHSCat.ofHom (schemePull s i (Y.δ (1 : Fin 2).succ)) :=
    (singularPull_comp s i _ _).symm.trans
      ((congrArg (singularPull s i) k).trans (singularPull_comp s i _ _))
  unfold absProjector
  erw [Category.assoc, Category.assoc, absTransfer_face, absTransfer_face,
    ← Category.assoc, ← Category.assoc, e]

include hY in
theorem absoluteVertex_injective :
    Function.Injective (MHSCat.hom (absoluteVertex s i Y)).toLinearMap := by
  rw [absoluteVertex_eq]
  exact Weights.FiniteTransfer.vertex_injective (Sp.pt s) hY (stable i)

include hY in
theorem absoluteVertex_exact :
    Function.Exact (MHSCat.hom (absoluteVertex s i Y)).toLinearMap
      ((MHSCat.hom (absFace s i Y 0)).toLinearMap - (MHSCat.hom (absFace s i Y 1)).toLinearMap) := by
  rw [absoluteVertex_eq]
  exact Weights.FiniteTransfer.vertex_exact (Sp.pt s) hY (stable i)

theorem absoluteVertex_projector :
    absoluteVertex s i Y ≫ absProjector s i hY = absoluteVertex s i Y := by
  have h : absoluteVertex s i Y ≫ absFace s i Y 0 =
      absoluteVertex s i Y ≫ absFace s i Y 1 := by
    apply MHSCat.hom_ext
    refine LinearMap.ext fun x => ?_
    exact sub_eq_zero.mp ((absoluteVertex_exact s i hY _).mpr ⟨x, rfl⟩)
  have k : absFace s i Y 0 ≫ absTransfer s i hY 0 = 𝟙 _ := by
    have := hY.proper 0
    have := hY.etale 0
    exact MHSCat.hom_ext (LinearMap.ext
      ((cover (Sp.pt s) (Y.δ (0 : Fin 2))).transferH_pullH
        (surjective_first (Sp.pt s) Y 0)))
  unfold absProjector
  erw [← Category.assoc, ← h, Category.assoc, k, Category.comp_id]

theorem absProjector_lift (x : MHSCat.of (schemeMHS s i (Y _⦋0⦌))) :
    ∃ y, MHSCat.hom (absoluteVertex s i Y) y = MHSCat.hom (absProjector s i hY) x := by
  apply (absoluteVertex_exact s i hY _).mp
  exact sub_eq_zero.mpr (congrArg (fun z => MHSCat.hom z x) (absProjector_invariant s i hY))

@[reassoc] theorem absProjector_natural (f : Y ⟶ Z)
    (hf : IsPullback (f.app (op ⦋1⦌)) (Y.δ 0) (Z.δ 0) (f.app (op ⦋0⦌))) :
    MHSCat.ofHom (singularPull s i (f.app (op ⦋0⦌))) ≫ absProjector s i hY =
      absProjector s i hZ ≫ MHSCat.ofHom (singularPull s i (f.app (op ⦋0⦌))) := by
  have := hY.proper 0
  have := hY.etale 0
  have := hZ.proper 0
  have := hZ.etale 0
  have h : MHSCat.ofHom (singularPull s i (f.app (op ⦋0⦌))) ≫ absFace s i Y 1 =
      absFace s i Z 1 ≫ MHSCat.ofHom (singularPull s i (f.app (op ⦋1⦌))) :=
    (singularPull_comp s i _ _).symm.trans
      ((congrArg (singularPull s i) (f.naturality (SimplexCategory.δ (1 : Fin 2)).op)).trans
        (singularPull_comp s i _ _))
  have k : MHSCat.ofHom (singularPull s i (f.app (op ⦋1⦌))) ≫ absTransfer s i hY 0 =
      absTransfer s i hZ 0 ≫ MHSCat.ofHom (singularPull s i (f.app (op ⦋0⦌))) :=
    morphism_baseChange s _ i hf
  unfold absProjector
  erw [← Category.assoc, h, Category.assoc, k, Category.assoc]

end StackMHS.Betti.SimplicialPair
